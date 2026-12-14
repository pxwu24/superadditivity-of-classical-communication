"""Sector computation for the quintic in the four-moment polynomial.

Positions are 5*r+h, translation character is +b.c in the ket.
All sums of roots of unity are accumulated as integer multiplicities before
the final square roots and 5x5 Fourier phases.
"""
import numpy as np
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement

_pair = np.array(list(product(range(5), repeat=2)), np.int64)
_trans = (_pair[None,:,0] + _pair[:,None,0])%5*5+(_pair[None,:,1]+_pair[:,None,1])%5
_coeff = np.array([103384,-182890,175592,0,-65336,0],np.int64)
_perms = np.array(list(permutations(range(5))),np.int64)
_cycles = np.array([[1,0,2,3,4],[1,2,0,3,4],[1,2,3,0,4],[1,0,3,2,4],[1,2,3,4,0],[1,2,0,4,3]],np.int64)
_hs = np.array(list(product(range(5),repeat=4)),np.int64)
_pow25 = 25**np.arange(4,-1,-1,dtype=np.int64)
_zeta = np.array([1,complex(0.30901699437494745,0.9510565162951535),
                  complex(-0.8090169943749475,0.5877852522924731),
                  complex(-0.8090169943749475,-0.5877852522924731),
                  complex(0.30901699437494745,-0.9510565162951535)])

def _code(x):
    return np.sort(x,axis=-1) @ _pow25

@lru_cache(None)
def _all():
    x=np.array(list(combinations_with_replacement(range(25),5)),np.int64)
    totals=_pair[x].sum(axis=1)%5
    return x, totals[:,0]*5+totals[:,1]

@lru_cache(None)
def _canonical(ar,ah):
    x,tot=_all()
    x=x[tot==ar*5+ah]
    codes=_code(_trans[:,x])
    return x[codes.min(axis=0)==codes[0]]

@lru_cache(None)
def _reps(ar,ah,br,bh):
    x=_canonical(ar,ah)
    stab=_code(_trans[:,x])==(x @ _pow25)[None,:]
    return x[~stab[(_pair @ [br,bh])%5!=0].any(axis=0)]

def _orbit_size(x):
    # Number of distinct ordered strings in one translation/permutation orbit.
    factors=1+np.tril(x[:,:,None]==x[:,None,:],-1).sum(axis=2)
    stab=(_code(_trans[:,x])==(x @ _pow25)[None,:]).sum(axis=0)
    return 3000//(factors.prod(axis=1)*stab)

class _Sector:
    def __init__(self,x,b):
        self.x=np.asarray(x,dtype=np.int64)
        self.n=len(x)
        self.size=_orbit_size(self.x)
        self.cphase=(-_pair @ b)%5
        allcodes=_code(_trans[:,self.x]).ravel()
        self.order=allcodes.argsort()
        self.codes=allcodes[self.order]

    def collect(self, strings, phases, src, weights=1):
        # Each sample is the image of one fixed ordered source string.
        # Equivariance lets us replace the sum on its entire orbit by
        # this single column, with normalization sqrt(|orb_in|/|orb_out|).
        codes=_code(strings)
        idx=np.searchsorted(self.codes,codes)
        idx=np.minimum(idx,len(self.codes)-1)
        good=(self.codes[idx]==codes)
        loc=self.order[idx]
        c,j=loc//self.n,loc%self.n
        i=np.arange(src.n)[:,None]
        key=(j*src.n+i)*5+(phases+self.cphase[c])%5
        # Exact: integer addends, absolute sum at most 120*sum(abs(coeff)).
        val=np.bincount(key.ravel(),weights=(good*weights).ravel(),
                        minlength=self.n*src.n*5).reshape(self.n,src.n,5)
        return val, np.sqrt(src.size[None,:]/self.size[:,None])

def _flag_one(src):
    # Compress each partial permutation. Symmetrize the source by all
    # 120 orderings. The inverse permutation is in the same conjugacy class.
    r,h=src.x//5,src.x%5
    y=(2*r-h)%5
    d=(h-r)%5
    dop=d[:,_perms]
    total=np.zeros((src.n,src.n,5),dtype=np.float64)
    for c,pi in zip(_coeff,_cycles):
        yp=y[:,_perms[:,pi]]
        out=(yp+dop)%5*5+(yp+2*dop)%5
        counts,scale=src.collect(out,0,src)
        total+=c*counts
    M=(total @ _zeta)*scale/1200000
    assert np.max(np.abs(M-M.T.conj()))<1e-12
    return (M+M.T.conj())*.5

@lru_cache(maxsize=32)
def _base(ar,ah,br,bh):
    s=_Sector(_reps(ar,ah,br,bh),np.array([br,bh]))
    return s,_flag_one(s)

def _rotation(src,dst,A,B,ah1):
    r,h=src.x//5,src.x%5
    if B==0:
        counts,scale=dst.collect(5*r[:,None,:]+(A*h[:,None,:])%5,0,src)
        return (counts @ _zeta)*scale
    # Only tuples of the target total position have nonzero overlap with
    # the bra. For fixed r this leaves exactly 5^4 second-coordinate tuples.
    j=np.column_stack((_hs,(ah1-_hs.sum(axis=1))%5))
    phases=((2*(h @ j.T)-A*((h*h).sum(axis=1)[:,None]+(j*j).sum(axis=1)[None,:]))
            *pow(int(2*B)%5,-1,5))%5
    counts,scale=dst.collect(5*r[:,None,:]+j[None,:,:],phases,src)
    U=(counts @ _zeta)*scale/np.sqrt(3125.)
    return U

def moment(a,b,reps):
    """M compressed to the (a,b) sector, in the given ordered basis."""
    ar,ah=map(int,a)
    br,bh=map(int,b)
    src=_Sector(reps,np.array([br,bh]))
    assert np.all((_pair[src.x].sum(axis=1)%5)==[ar,ah])
    assert src.n in (190,195)
    M=np.zeros((src.n,src.n),dtype=np.complex128)
    for A,B in [(1,0),(-1,0),(2,2),(2,-2),(-2,2),(-2,-2)]:
        ah1=(A*ah-B*bh)%5
        bh1=(A*bh-2*B*ah)%5
        dst,M1=_base(ar,ah1,br,bh1)
        U=_rotation(src,dst,A,B,ah1)
        assert U.shape==M.shape
        assert np.max(np.abs(U.T.conj() @ U-np.eye(src.n)))<1e-12
        M+=U.T.conj() @ M1 @ U
    M/=6
    assert np.max(np.abs(M-M.T.conj()))<1e-12
    return (M+M.T.conj())*.5

if __name__=='__main__':
    import time
    tic=time.time()
    for ar,ah,br,bh in [(0,0,0,0),(1,1,0,0),(1,2,1,4),(1,0,2,0),(0,1,0,0)]:
        X=_reps(ar,ah,br,bh)
        M=moment([ar,ah],[br,bh],X)
        ev=np.linalg.eigvalsh(M)
        print((ar,ah,br,bh),len(X),ev[0],ev[-1],M.trace(),time.time()-tic,flush=True)
