import numpy as np, scipy.linalg as la, itertools as it, time
from moment import _pair as p,_trans as tr,_reps,_zeta as w,moment
from functools import lru_cache
def digits(a):
    return a[...,0]%5*5+a[...,1]%5
def rot4(t,m):
    # kernel zeta^(2m(3(x^2+y^2)-2xy))/sqrt(5)
    # on sum zero tuples, Fourier transformation of remaining relative variables
    v=zero[:,:,t]; g=zero[:,:,1-t]
    gr,key=np.unique(np.sort(g,axis=1),axis=0,return_inverse=True)
    n=1+np.tril((zero[:,:,None,:]==zero[:,None,:,:]).all(axis=-1),-1).sum(axis=2)
    size=24//n.prod(axis=1)
    U=np.zeros((819,819),complex)
    for k in range(len(gr)):
        j=np.where(key==k)[0]
        f=v[j]
        h=g[j]
        r=(f*f).sum(1)
        C=np.zeros((len(j),len(j),5),int)
        for pi in it.permutations(range(4)):
            i,l=np.nonzero((h[:,pi][:,None,:]==h[None,:,:]).all(-1))
            z=(m*2*(3*(r[i]+r[l])-2*(f[:,pi][i]*f[l]).sum(1)))%5
            C[i,l,z]+=1
        U[np.ix_(j,j)]=(C@w)*np.sqrt(size[j,None]*size[None,j]/125)/24
    return U
def rotD(t,m):
    j=p[:,t]; g=p[:,1-t]
    i=j[:,None]; z=(-3*m*2*(3*(i*i+j*j)-2*i*j))%5
    return w[z]*(g[:,None]==g[None,:])/np.sqrt(5)
def basis(fn):
    A=fn(0,1); B=fn(1,2)
    print('unit error',*[la.norm(X@X.T.conj()-np.eye(len(A))) for X in (A,B)],la.norm(A@B-B@A))
    H=A.real+.291*A.imag+1.217*B.real+.575*B.imag
    ev,V=la.eigh(H,driver='evd')
    z=np.array([np.diag(V.T@U@V) for U in (A,B)]).T
    chars=np.rint(np.angle(z)*6/np.pi).astype(int)%12
    assert (chars%2==chars[0]%2).all()
    z0=np.exp(1j*np.pi*chars/6)
    print('basis errs',la.norm(V.T@V-np.eye(len(H))),*[la.norm(U@V-V*z0[:,j]) for j,U in enumerate((A,B))])
    assert all(la.norm(U@V-V*z0[:,j])<1e-8 for j,U in enumerate((A,B)))
    ind=np.argsort(chars[:,0]*12+chars[:,1])
    return V[:,ind],chars[ind]
def parityD(t):
    signs=np.ones(2,int);signs[t]=-1
    return digits(p*signs)
def parityW(t):
    signs=np.ones(2,int);signs[t]=-1
    return code4(digits(zero*signs))
def phase(vect,par,mask):
    sign=np.ones(len(vect))
    for t in range(2):
        if mask[t]:
            idx=par(t)
            sign*=np.rint((vect[idx]*vect).sum(axis=0))
    return np.where(sign==1,1.,1j)
pow4=25**np.arange(3,-1,-1)
def code4(x):return np.searchsorted(codez,np.sort(x,axis=-1)@pow4)
def embed(a,b,x):
    P=np.zeros((819,len(x)),complex)
    sta=(np.all(np.sort(tr[:,x],axis=-1)==x[None,:,:],axis=-1)).sum(axis=0)
    for z in range(5):
        j=x[:,z]
        k=np.flatnonzero((j!=x[:,z-1])|(z==0))
        y=digits(p[np.delete(x,z,1)]-p[j,None,:]+a)
        loc=code4(y)
        n=(x==j[:,None]).sum(axis=1)
        P[loc[k],k]+=w[(-p[j[k]]@b)%5]*np.sqrt(n[k]/(5*sta[k]))
    assert la.norm(P.conj().T@P-np.eye(len(x)))<1e-12
    return P
def realbasis(P):
    # Antiunitary conjugation acts monomially on the input columns.
    R=P.conj().T@P.conj()
    j=abs(R).argmax(axis=0)
    H=np.zeros_like(R)
    for k,l in enumerate(j):
        c=R[l,k]
        assert abs(abs(c)-1)<1e-9 and j[l]==k
        c/=abs(c)
        if l==k:
            H[k,k]=np.sqrt(c)
        elif k<l:
            H[k,k]=1/np.sqrt(2)
            H[l,k]=c/np.sqrt(2)
            H[k,l]=1j/np.sqrt(2)
            H[l,l]=-1j*c/np.sqrt(2)
    return H
def parity(a,b):
    L=np.zeros((25,25),complex)
    L[digits(2*a-p),np.arange(25)]=w[((p-a)@b)%5]/5
    return L
xx=np.array(list(it.combinations_with_replacement(range(25),4)))
zero=p[xx[(p[xx].sum(axis=1)%5==0).all(axis=1)]]
codez=digits(zero)@pow4
ls=[(0,0),(1,0),(2,0),(0,1),(0,2)]
sectors=[(np.array(a),np.array(b)) for a,b in [tuple(zip(*c)) for c in it.product(ls,repeat=2)]]
mu=np.array([6**np.count_nonzero(a+b) for a,b in sectors])
def build():
    D,dc=basis(rotD); W,wc=basis(rot4)
    ch=(dc[:,None,:]+wc[None,:,:])%12//2
    ch=ch[:,:,0]*6+ch[:,:,1]
    print('blocks',np.bincount(ch.ravel()))
    np.savez('base.npz',D=D,W=W,dc=dc,wc=wc,ch=ch,mu=mu)
    for s,(a,b) in enumerate(sectors):
        x=_reps(*a,*b); P=embed(a,b,x)
        L=parity(a,b)
        E=W.T@P
        B=D.T@L@D
        h=phase(W,parityW,b!=0)
        H=realbasis(h[:,None].conj()*E)
        R=h[:,None].conj()*(E@H)
        M=moment(a,b,x)
        N=H.T.conj()@M@H
        print(s,a,b,len(x),la.norm(N.imag),la.norm(R.imag),la.norm(M),flush=True)
        assert la.norm(R.imag)<1e-8 and la.norm(N.imag)<1e-8
        np.savez(f's{s}.npz',M=M,H=H,N=N.real,R=R.real,h=h,B=B)
if __name__=='__main__': build()

