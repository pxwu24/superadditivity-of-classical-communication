"""Integer grid arithmetic and the proposed (unaveraged) positive matrix."""
import ctypes as ct
from pathlib import Path
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import numpy as np

if not __debug__:
    raise RuntimeError('Run without the -O or -OO flags')
q = 1 << 48
LIMIT = 1 << 57
here = Path(__file__).resolve().parent
suffix = 'dll' if sys.platform == 'win32' else 'so'
def load_kernel():
    import os, shutil, subprocess
    library = here / ('fixed.' + suffix)
    source = here / 'fixed.c'
    if not library.exists() or library.stat().st_mtime < source.stat().st_mtime:
        compiler = os.environ.get('CC') or shutil.which('clang') or shutil.which('gcc')
        if not compiler:
            raise RuntimeError('Install Clang or GCC with signed __int128, or set CC')
        flags = ['-O3', '-std=c11', '-shared']
        if sys.platform != 'win32':
            flags.append('-fPIC')
        subprocess.run([compiler, *flags, str(source), '-o', str(library)], check=True, cwd=here)
    return ct.CDLL(str(library))

lib = load_kernel()
i, ptr = ct.c_int, np.ctypeslib.ndpointer(dtype=np.int64, flags='C_CONTIGUOUS')
lib.dots.argtypes = [i,i,i,i,i,ptr,ptr,ptr]
lib.propose.argtypes = [i,ptr,ptr]
lib.contract.argtypes = [i,ptr,ptr,ptr,ptr,ptr,ptr]
for function in (lib.dots,lib.propose,lib.contract): function.restype = i
digest = '9f3464b5116e4e2e10705629a0c27fa6256f878279ac60c8b2597adf41c55caa'

def top(A):
    return max(abs(int(A.max())),abs(int(A.min())))

def conj(A):
    assert A.ndim == 3 and A.shape[2] == 2 and top(A)<LIMIT
    out=A.copy()
    out[:,:,1]*=-1
    return out

def adj(A):
    return conj(A.swapaxes(0,1))

def mul(A,B):
    m,k = A.shape[:2]
    n = B.shape[1]
    assert B.shape[0]==k
    assert A.shape in ((m,k),(m,k,2)) and B.shape in ((k,n),(k,n,2))
    c = np.empty((m,n) if A.ndim==B.ndim==2 else (m,n,2),np.int64)
    rc = lib.dots(m,n,k,A.ndim-1,B.ndim-1,np.ascontiguousarray(A),
                  np.ascontiguousarray(B.swapaxes(0,1)),c)
    if rc: raise ArithmeticError(('fixed product rejected',rc,A.shape,B.shape))
    return c

def factor(slack):
    n=len(slack)
    assert slack.shape==(n,n,2)
    R = np.zeros_like(slack,order='C')
    rc=lib.propose(n,np.ascontiguousarray(slack),R)
    if rc: raise ArithmeticError(('factor proposal failed',rc))
    return R

def readarray(data,key,shape,bits):
    a=data[key]
    assert a.shape==shape and a.dtype==np.dtype('<i8' if bits==45 else '<i4')
    if bits==0:
        assert a.min()>=0 and a.max()<=10 and (a%2==0).all()
        return a.astype(np.int64)//2
    assert top(a)<(1<<(bits+9))
    return a.astype(np.int64)*(1<<(48-bits))

def groups(c,d):
    z=(c[:,None,:]+d[None,:,:])%6
    return z[:,:,0]*6+z[:,:,1]

class Witness:
    def __init__(self,filename,workers):
        # The digest is for provenance. Feasibility is tested from the entries.
        if Path(filename).resolve() == (here / 'cycles.npz').resolve():
            if sha256(Path(filename).read_bytes()).hexdigest() != digest:
                raise ValueError('Reference witness digest mismatch')
        with np.load(filename,allow_pickle=False) as data:
            self.D=readarray(data,'D',(25,25),45)
            self.W=readarray(data,'W',(819,819),45)
            dc=readarray(data,'dc',(25,2),0)
            wc=readarray(data,'wc',(819,2),0)
            ch=groups(dc,wc)
            sz=np.bincount(ch.ravel()).astype(np.int64)
            assert len(sz)==36 and 0<min(sz) and max(sz)<=600
            F=[]
            for k,n in enumerate(sz):
                key='F%d'%k
                raw=data[key]
                assert raw.ndim==2 and raw.shape[0]==n and 1<=raw.shape[1]<=n
                F.append(readarray({key:raw},key,raw.shape,30))
        self.defects=[]
        for V in self.D,self.W:
            H=mul(V.T,V)
            H[np.diag_indices(len(V))]-=q
            self.defects.append(top(H))
        assert max(self.defects)<=q>>22
        def gram(f):
            c=mul(f,f.T)
            # Round component moduli up to a 2^-15 grid. At most 600^2
            # terms, each <= (512*2^15)^2. Accumulate row sums in int64,
            # then use unbounded Python integers for the total.
            mag=(np.abs(c)+(1<<33)-1)>>33
            mass=sum(map(int,(mag*mag).sum(axis=1,dtype=np.int64)))
            return c,mass
        with ThreadPoolExecutor(workers) as pool:
            grams=list(pool.map(gram,F))
        self.mass=sum(m for _,m in grams)
        assert self.mass<=(500<<15)**2
        loc=np.empty_like(ch)
        for k,n in enumerate(sz): loc[ch==k]=np.arange(n)
        # For each (u,v) select all (i,j) with dc[j]-dc[i]=wc[u]-wc[v].
        # A group with no (i,j) contributes the empty dot product.
        group=groups(wc,-wc).ravel()
        dd=groups(-dc,dc)
        edge=[np.flatnonzero(dd.ravel()==k) for k in range(36)]
        start=np.cumsum([0]+[len(x) for x in edge],dtype=np.int64)
        edge=np.concatenate(edge).astype(np.int64)
        assert start[0]==0 and start[-1]==625 and (np.diff(start)>=0).all()
        assert np.array_equal(np.sort(edge),np.arange(625))
        assert group.shape==(819*819,) and 0<=group.min() and group.max()<36
        lens=np.diff(start)[group]
        base=np.cumsum(lens)-lens
        assert int(lens.sum())==sum(int(n)**2 for n in sz)
        packed=np.empty(int(lens.sum()),np.int64)
        cg=np.concatenate([c.ravel() for c,_ in grams])
        offsets=np.cumsum(sz*sz)-sz*sz
        for k in range(36):
            ij=edge[start[k]:start[k+1]]
            if not len(ij): continue
            uv=np.flatnonzero(group==k)
            u,v=uv[:,None]//819,uv[:,None]%819
            i,j=ij[None,:]//25,ij[None,:]%25
            color=ch[i,u]
            assert (color==ch[j,v]).all()
            index=offsets[color]+loc[i,u]*sz[color]+loc[j,v]
            packed[base[uv,None]+np.arange(len(ij))]=cg[index]
        assert top(packed)<LIMIT
        self.layout=tuple(np.ascontiguousarray(a,dtype=np.int64) for a in (group,start,edge,packed))
    def contract(self,L):
        assert L.shape==(25,25,2)
        A=np.empty((819,819,2),np.int64)
        rc=lib.contract(819*819,*self.layout,np.ascontiguousarray(conj(L)),A)
        if rc: raise ArithmeticError(('contraction overflow',rc))
        return A

