"""Check the unaveraged SDP witness in every displacement sector.

No eigenvalues, floating-point factorizations, group rotations of the
witness, or external linear algebra are needed. See proof.md.
"""
from argparse import ArgumentParser
import sys
if __name__ == '__main__' and sys.argv[1:] == ['--elementary']:
    from elementary import run
    from product import run as product_check
    run()
    product_check()
    raise SystemExit(0)
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path
from hashlib import sha256
from time import monotonic
from fractions import Fraction as Fr
import numpy as np
import entries as en
from grid import adj,mul,top,factor,Witness,q,here
if not __debug__:
    raise RuntimeError("enable assertions")
assert en.q==q==2**48
p=en._pair
flags=[(1,0),(-1,0),(2,2),(2,-2),(-2,2),(-2,-2)]
target=(226971*q+50000)//100000   # 2.26971
assert Fr(226971,100000)==Fr('2.26971')
order=list(product(range(5),repeat=4))   # ar,br,ah,bh
assert len(set(order))==625
four=np.array(list(combinations_with_replacement(range(25),4)),np.int64)
zero=four[(p[four].sum(axis=1)%5==0).all(axis=1)]
power=np.array([25**3,25**2,25,1],np.int64)
codes=(zero*power).sum(axis=1)
assert len(codes)==819 and (np.diff(codes)>0).all()

def digits(a):
    return a[...,0]%5*5+a[...,1]%5

def embed(a,b,x):
    # Group the repeats BEFORE rounding. Removing a distinct position j
    # yields a centered row. Equal rows arise in exactly h copies, of equal
    # multiplicity and phase. Distinct orbit columns have disjoint supports.
    n=len(x)
    st=(np.sort(en._trans[:,x],axis=-1)==x[None,:,:]).all(axis=-1).sum(axis=0)
    ii,zz=np.where(np.column_stack((np.ones(n,bool),x[:,1:]!=x[:,:-1])))
    j=x[ii,zz]
    m=(x[ii]==j[:,None]).sum(axis=1)
    other=np.array([[i for i in range(5) if i!=z] for z in range(5)],np.int64)
    beta=digits(p[x[ii[:,None],other[zz]]]-p[j,None,:]+a)
    code=(np.sort(beta,axis=1)*power).sum(axis=1)
    rows=np.searchsorted(codes,code)
    assert (codes[rows]==code).all()
    phase=(-p[j]*b).sum(axis=1)%5
    # Check the column, frequency and multiplicity for all duplicates.
    rank=rows.argsort()
    rr=rows[rank]
    eq=rr[1:]==rr[:-1]
    for v in (ii,m,phase):
        u=v[rank]
        assert (u[1:][eq]==u[:-1][eq]).all()
    assert (np.bincount(rows)[rows]==st[ii]).all()
    sel=rank[np.r_[True,~eq]]
    w=m[sel]*st[ii[sel]]
    col=ii[sel]
    mass=np.zeros(n,np.int64)
    np.add.at(mass,col,w)
    assert (mass==5).all()
    P=np.zeros((819,n,2),np.int64)
    P[rows[sel],col]=[en.root_grid(e,t,5) for e,t in zip(phase[sel],w)]
    return P

def parity(a,b):
    L=np.zeros((25,25,2),np.int64)
    e=((p-a)*b).sum(axis=1)%5
    L[digits(2*a-p),np.arange(25)]=[en.root_grid(z,1,25) for z in e]
    return L

def moment(src,ar,ah,br,bh):
    Z=np.zeros((src.n,src.n,2),np.int64)
    for A,B in flags:
        h=(A*ah-B*bh)%5
        k=(A*bh-2*B*ah)%5
        dst,M1=en._base(ar,h,br,k)
        U=en._rotation(src,dst,A,B,h)
        assert U.shape==Z.shape
        Z+=mul(mul(adj(U),M1),U)
    # Nearest grid point for the average, including negative numbers.
    return (Z+3)//6

def without_ppt(M):
    # A single real vector in the zero sector. Its Rayleigh quotient
    # needs no eigenvalue solver. The moment rounding bound is < 1e-7.
    x=[0,-5715,4838,388283,-5310,-23775,-23775,-5310,-385736,26505,6865,6865,26505,-105385,82027,51389,-158771,-15138,-158771,51389,-51369,166297,34509,166297,-51369,51662,-167878,-167878,51662,-34168,-50423,157481,157481,-50423,14962,51662,-34168,51662,-167878,-167878,-50423,14962,-50423,157481,157481,51389,51389,-158771,-15138,-158771,-51369,-51369,166297,34509,166297,-3211256,1317,8384,8384,1317,3277496,-49820,-34811,1438370,6247,58489,34718,-9713,-6125,-1402744,964212,50000,58489,-2937,-57955,-928260,964212,6247,-2937,-928260,-57955,1438370,-9713,-6125,-1402744,34718,50000,1317,58489,8384,6247,8384,6247,1317,58489,-9713,-2937,-2937,-9713,-57955,-6125,-49820,-34811,-6125,-57955,-842,-23857,166132,-23857,128347,128347,36235,-229465,36235,-125050,-125050,-36506,-36506,123252,226467,123252,24363,24363,-129236,-170072,-129236,-66153,1044926,1477933,16772,-97570,-1010093,16772,1477933,1044926,-1010093,-97570,-74102,-3157331,-1442937,22714,-74102,-12432,3209990,-1442937,22714,1477933,1477933,1044926,-3157331,1044926,-1442937,-1010093,-1010093,-1442937,3209990,15855,97329,-16409,-26147,-26147,68082,97329,-16409,70934,70934,-967,15317,-10127,-10127,15317,11075,1137,-4001,-92037,-15120,70208,-4001,-15120,1137,70208,11075,-92037,3623,3623,-698,1150,1698,1611,1698,-698,1611,957,957,1150]
    assert len(x)==len(M)==195
    den=q*sum(t*t for t in x)
    num=sum(a*b*int(M[i,j,0]) for i,a in enumerate(x) for j,b in enumerate(x))
    assert den>0 and Fr(num,den)-Fr(1,10**7)>Fr('3.707103')
    print('No PPT constraint: certified Rayleigh lower bound > 3.707103.',flush=True)

def check_sector(w,label):
    ar,br,ah,bh=label
    a,b=np.array([ar,ah],np.int64),np.array([br,bh],np.int64)
    src,_=en._base(ar,ah,br,bh)
    n=src.n
    assert n==(195 if label==(0,0,0,0) else 190)
    assert ((p[src.x].sum(axis=1)%5)==a).all()
    M=moment(src,ar,ah,br,bh)
    if label==(0,0,0,0): without_ppt(M)
    P=embed(a,b,src.x)
    E=mul(P.swapaxes(0,1),w.W).swapaxes(0,1)
    L=mul(mul(w.D.T,parity(a,b)),w.D)
    A=w.contract(L)
    # Compute E* A first, reducing peak size of temporary arrays.
    T=mul(mul(adj(E),A),E)
    slack=-M-T
    slack[np.diag_indices(n)[0],np.diag_indices(n)[1],0]+=target
    R=factor(slack)
    gap=top(slack-mul(R,adj(R)))
    assert gap<=q>>35,(label,gap)
    # Numerical independence of the proposal: only the last test uses R.
    key=sha256()
    for v in (M,T,R): key.update(v.astype('<i8',copy=False).tobytes())
    return (ar,ah,br,bh,n,gap,key.hexdigest())

def budgets():
    # Rational arithmetic. Each bound is rounded upwards on purpose.
    u=Fr(1,q)
    d=Fr('1.001')
    assert (819*(Fr(1,2**22)+u)+1)<d*d
    g=1800*u
    assert 500+g<501
    e=(800*d+400)*u
    l=(50*d*d+25*(d+1))*u
    assert d+e<Fr('1.002') and d*d+l<Fr('1.003') and 501*d*d<503
    a=501*l+Fr('1.003')*g+819*u
    c=Fr('1.002')**2*a+503*(2*d+e)*e+(400*Fr('1.002')+195)*u
    f=30*195*u
    m=f*(1+f)**2+53*(2*f+f*f)+(2+f)*195*u+195*u
    r=390*Fr(1,2**35)
    z=196*u
    assert m<Fr('0.0000001') and c<Fr('0.0000002')
    assert r<Fr('0.000000012') and z<Fr('0.000000001')
    assert m+c+r+z<Fr('0.00000002')
    assert Fr('2.26971')+m+c+r+z<Fr('2.269711')
    assert Fr('3.075')-Fr('2.269711')==Fr('0.805289')
    return tuple((x.numerator*10**12+x.denominator-1)//x.denominator for x in (m,c,r,z,m+c+r+z))

def run(args):
    assert 1<=args.workers<=32
    tick=monotonic()
    print('Input SHA256',sha256(args.factors.read_bytes()).hexdigest(),flush=True)
    print('Error ceilings in units of 10^-12 (M, compression, residual, final rounding, total):',budgets(),flush=True)
    w=Witness(args.factors,args.workers)
    print('Basis Gram component defects in grid units:',w.defects,flush=True)
    print('Squared Gram norm upper bound:',w.mass,'/ 2^30',flush=True)
    if args.sample:
        print('SAMPLE ONLY. No global conclusion.',flush=True)
        for label in [order[0],order[3],order[177],order[494]]:
            print(check_sector(w,label),flush=True)
        return
    allrows=[]
    with ThreadPoolExecutor(args.workers) as pool:
        for row in pool.map(lambda s:check_sector(w,s),order):
            allrows.append(row)
            if len(allrows)%25==0 or len(allrows)==1:
                print('Checked',len(allrows),'sectors. Max component in grid units',
                      max(r[5] for r in allrows),'elapsed seconds',int(monotonic()-tick),flush=True)
    assert set(r[:4] for r in allrows)==set(order) and len(allrows)==625
    assert sum(r[4] for r in allrows)==118755
    report='ar,ah,br,bh,dimension,max_residual_grid_units,sha256_M_T_R\n'
    report+=''.join(','.join(map(str,row))+'\n' for row in sorted(allrows))
    if args.csv:
        args.csv.write_text(report,encoding='ascii',newline='\n')
    print('Canonical sector report SHA256',sha256(report.encode('ascii')).hexdigest())
    print('PASS: 625/625, total dimension 118755. No rotation average.')
    print('Maximum residual component:',max(r[5] for r in allrows),'* 2^-48. Threshold: 2^-35.')
    print('Certified upper bound 2.269711. Mean single-use entropy >= 0.805289 nats.')

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--factors',type=Path,default=here/'cycles.npz' if (here/'cycles.npz').exists() else here/'proposal.npz')
    parser.add_argument('--csv',type=Path,help='Write the per-sector results on success')
    parser.add_argument('--sample',action='store_true',help='Only a four-sector smoke test')
    args=parser.parse_args()
    if not args.factors.is_file():
        parser.error('Missing witness. Run python rebuild.py first, use --factors PATH, or run check.py --elementary.')
    from elementary import run as elementary_checks
    from product import run as product_check
    elementary_checks()
    product_check()
    run(args)

