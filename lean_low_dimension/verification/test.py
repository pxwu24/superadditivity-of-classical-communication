"""Deterministic cross-checks with slow, independent integer routines.

For debugging only. The all-sector proof uses check.py.
"""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from random import Random
import numpy as np
from entries import root_grid,_grid
from grid import here,q,mul,adj,top,Witness,factor
rng=Random(213)
def rn(x):
    return (1 if x>=0 else -1)*((abs(x)+q//2)//q)

def check_mul():
    for k in (1,5,190,819):
        for r,s in [(1,1),(1,2),(2,1),(2,2)]:
            def operand(n,a):
                return np.array([rng.randrange(-q,q) for _ in range(n*k*a)],np.int64).reshape(n,k,a)
            A=operand(5,r)
            B=operand(4,s)
            A[2,:3*k//4]=0
            C=mul(A[:,:,0] if r==1 else A,
                  B[:,:,0].T if s==1 else B.swapaxes(0,1))
            for i in range(5):
                for j in range(4):
                    re=im=0
                    for a,b in zip(A[i].tolist(),B[j].tolist()):
                        ar,ai=(a+[0])[:2]
                        br,bi=(b+[0])[:2]
                        re+=ar*br-ai*bi
                        im+=ar*bi+ai*br
                    assert np.array_equal(np.atleast_1d(C[i,j]),[rn(re),rn(im)][:max(r,s)])
    assert mul(np.array([[-1,0],[0,1]],np.int64),np.array([[q//2],[q//2]],np.int64)).tolist()==[[-1],[1]]
    for a,b in [(1<<57,1),(1<<56,1<<56)]:
        try: mul(np.array([[a]],np.int64),np.array([[b]],np.int64))
        except ArithmeticError: pass
        else: raise AssertionError("guard failed")
    S=np.zeros((3,3,2),np.int64)
    S[:,:,0]=np.eye(3,dtype=np.int64)*q
    R=factor(S)
    assert top(S-mul(R,adj(R)))==0

def check_roots():
    # Independent rational intervals for the nested radicals.
    scale=1<<180
    def sqrtint(x):
        lo=isqrt(int(x[0]*scale**2))
        hi=isqrt(int(x[1]*scale**2))+1
        return F(lo,scale),F(hi,scale)
    def times(x,c):
        a,b=x[0]*c,x[1]*c
        return min(a,b),max(a,b)
    def add(*xs): return tuple(map(sum,zip(*xs)))
    def const(k): return (F(k),F(k))
    z=sqrtint(const(5))
    u=sqrtint(add(const(10),times(z,2)))
    v=sqrtint(add(const(10),times(z,-2)))
    for _ in range(1200):
        n=[rng.randrange(-2000000,2000000) for i in range(5)]
        a,b=rng.randrange(1,3001),rng.randrange(1,3001)*rng.choice([1,3125,1200000**2])
        g=sqrtint(const(F(a,b)))
        re=add(const(4*n[0]-sum(n[1:])),times(z,n[1]+n[4]-n[2]-n[3]))
        im=add(times(u,n[1]-n[4]),times(v,n[2]-n[3]))
        for v0,x in zip(_grid(*n,a,b),(re,im)):
            for l in x:
                for h in g: assert abs(l*h*(q//4)-v0)<=F(1,2)
    assert root_grid(0,1,4*q*q)==(1,0)

def check_layout(path):
    w=Witness(path,2)
    H=np.array([rng.randrange(-q,q) for _ in range(1250)],np.int64).reshape(25,25,2)
    A=w.contract(H)
    with np.load(path,allow_pickle=False) as f:
        dc=f['dc'].tolist()
        wc=f['wc'].tolist()
        # Build the direct sum in literal lexicographic order.
        blocks=[{} for _ in range(36)]
        loc={}
        for i in range(25):
            for u in range(819):
                k,l=[((a+b)%12)//2 for a,b in zip(dc[i],wc[u])]
                h=k*6+l
                loc[i,u]=(h,len(blocks[h]))
                blocks[h][i,u]=True
        factors=[f['F%d'%i] for i in range(36)]
        for u,v in [(0,0),(818,818),(0,818)]+[(rng.randrange(819),rng.randrange(819)) for _ in range(100)]:
            re=im=0
            for i in range(25):
                h,r=loc[i,u]
                for j in range(25):
                    t,s=loc[j,v]
                    if t==h:
                        g=sum(x*y for x,y in zip(factors[h][r].tolist(),factors[h][s].tolist()))
                        g=rn(g*(1<<36))
                        re+=int(H[i,j,0])*g
                        im-=int(H[i,j,1])*g
            assert A[u,v].tolist()==[rn(re),rn(im)]

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--factors',type=Path,default=here/'cycles.npz' if (here/'cycles.npz').exists() else here/'proposal.npz')
    args=parser.parse_args()
    if not args.factors.is_file():
        parser.error('Missing witness. Run python rebuild.py first, or use --factors PATH.')
    check_mul()
    print("Integer-dot, guard and tie tests passed.")
    check_roots()
    print("1200 rational interval tests of algebraic entries passed.")
    check_layout(args.factors)
    print("103 direct contractions reproduced.")

