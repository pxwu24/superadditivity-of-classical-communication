import numpy as np, scipy.linalg as la, time,os, sys
from concurrent.futures import ThreadPoolExecutor
pool=ThreadPoolExecutor(int(os.environ.get('THREADS','6')))
def many(f,*args):return list(pool.map(f,*args))
ns=range(25)
def load():
    global ch, wc, dc, mu, sizes, offset, loc, groups, L, sign, R, D, B, N, hs
    base=np.load('base.npz')
    ch,wc,dc,mu=[base[k] for k in ['ch','wc','dc','mu']]
    sizes=np.bincount(ch.ravel())
    offset=np.cumsum(np.r_[0,sizes**2])
    loc=np.zeros_like(ch)
    for k in range(36):
        loc[ch==k]=np.arange(sizes[k])
    B=[];R=[];hs=[];N=[]
    sign=np.empty((25,819*819),np.int8)
    for s in ns:
        with np.load(f's{s}.npz') as f:
            B.append(f['B'])
            R.append(np.ascontiguousarray(f['R']))
            N.append(np.ascontiguousarray(f['N']))
            h=f['h']
            hs.append(h)
            c=h[:,None]*h.conj()
            sign[s]=(c.real+c.imag).ravel()
    B=np.array(B)
    L=(B.real-B.imag).reshape(25,-1)
    D=[2.269694*np.eye(len(x))-x for x in N]
    # Groups of matching rotation characters
    def diff(c):
        r=(c[:,None,:]-c[None,:,:])%12//2
        return r[:,:,0]*6+r[:,:,1]
    dw=diff(wc); dd=diff(dc).T
    groups=[]
    for k in range(36):
        i,j=np.where(dd==k); u,v=np.where(dw==k)
        q=ch[i[:,None],u]
        assert (q==ch[j[:,None],v]).all()
        ix=offset[q]+sizes[q]*loc[i[:,None],u]+loc[j[:,None],v]
        groups.append(((u*819+v).astype(np.int32),ix.astype(np.int32),np.ascontiguousarray(L[:,i*25+j])))
    assert sum(y.size for _,y,_ in groups)==offset[-1]
def forward(X):
    A=np.empty((25,819*819))
    def lift(s):
        U=R[s]
        A[s]=((U@X[s])@U.T).ravel()
        A[s]*=sign[s]
        A[s]*=mu[s]
    many(lift,ns)
    Y=np.empty(offset[-1])
    def place(t):
        ix,iy,K=t
        Y[iy]=K.T@A[:,ix]
    many(place,groups)
    return Y
def backward(Y):
    A=np.empty((25,819*819))
    def place(t):
        ix,iy,K=t
        A[:,ix]=K@Y[iy]
    many(place,groups)
    def sub(s):
        U=R[s]
        A[s]*=sign[s]
        return (U.T@A[s].reshape(819,819))@U
    return many(sub,ns)
def views(Y):
    return [Y[a:b].reshape(n,n) for n,a,b in zip(sizes,offset,offset[1:])]
def project(x):
    d,O=la.eigh(x,driver='evd',check_finite=False)
    k=np.searchsorted(d,0)
    if 2*k<len(d):
        f=O[:,:k]*np.sqrt(-d[:k]);return x+f@f.T
    f=O[:,k:]*np.sqrt(d[k:]);return f@f.T
def negstats(Z):
    d=many(np.linalg.eigvalsh,Z)
    return min(v.min() for v in d),np.sqrt(sum(m*np.sum(np.minimum(v+.000016,0)**2) for m,v in zip(mu,d)))
def run(n):
    load(); start=time.perf_counter()
    Z=D.copy()
    Y=np.zeros(offset[-1])
    print('D',negstats(D),flush=True)
    T=forward(D); E=backward(T)
    print('norms',np.sqrt(sum(m*la.norm(z)**2 for z,m in zip(D,mu))),la.norm(T),
          'iso error',max(la.norm(d-e) for d,e in zip(D,E)),flush=True)
    del T,E
    for j in range(n+1):
        tic=time.perf_counter()
        P=np.empty_like(Y)
        def one(x,t):t[:]=project(x)
        many(one,views(Y),views(P))
        tt=time.perf_counter()
        if j%10==0 or j in (1,2,5,n):
            slack=[d-e for d,e in zip(D,backward(P))]
            amin,hs=negstats(slack)
            print('trial',j,'lambda',2.269694-amin,'hs',hs,'norm',la.norm(P), 'elapsed',round(time.perf_counter()-start,2),flush=True)
            if j==n:
                np.save('candidate.npy',P)
                print('saved',j,flush=True)
                break
        P*=2; P-=Y
        U=[d-e for d,e in zip(D,backward(P))]
        tu=time.perf_counter()
        V=forward([u+z-2*t for u,z,t in zip(U,Z,many(project,Z))])
        tv=time.perf_counter()
        Z=[.09*z+.91*u for z,u in zip(Z,U)]
        Y*=.09; P+=V; P*=.91; Y+=P
        del V,P
        if j<5 or j%10==0:print('time',j,*[round(t,2) for t in [tt-tic,tu-tt,tv-tu,time.perf_counter()-tv]],flush=True)
if __name__=='__main__': run(int(sys.argv[1]))
