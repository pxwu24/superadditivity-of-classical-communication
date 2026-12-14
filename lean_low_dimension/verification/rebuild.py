"""Optional floating-point search. This program does not certify an upper bound.

Example: python rebuild.py --out proposal.npz
Then run python check.py --factors proposal.npz --csv new.csv
Different BLAS or LAPACK implementations need not generate identical bytes.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import scipy.linalg as la

here=Path(__file__).resolve().parent

def packed(a,bits):
    assert np.isrealobj(a) and np.isfinite(a).all()
    rounded=np.rint(a*2**bits)
    t='<i8' if bits==45 else '<i4'
    if np.max(np.abs(rounded))>=2**(np.iinfo(t).bits-1):
        raise OverflowError('factor too large')
    return rounded.astype(t)

def pack(work,out):
    rng=np.random.default_rng(20261213)
    with np.load(work/'base.npz',allow_pickle=False) as data:
        result={k:packed(data[k],45) for k in ('D','W')}
        for k in ('dc','wc'):
            assert data[k].min()>=0 and data[k].max()<=10 and (data[k]%2==0).all()
            result[k]=data[k].astype('<i4')
        sizes=np.bincount(data['ch'].ravel())
        assert len(sizes)==36 and sizes.sum()==25*819
    blocks=np.load(work/'candidate.npy',allow_pickle=False)
    assert blocks.ndim==1 and len(blocks)==np.sum(sizes**2)
    pos=0
    norm2=0.
    for k,n in enumerate(sizes):
        Y=blocks[pos:pos+n*n].reshape(n,n)
        pos+=n*n
        d,V=la.eigh((Y+Y.T)/2,driver='evd')
        keep=d>1.e-11
        Z=V[:,keep]*np.sqrt(d[keep])
        r=max(1,Z.shape[1])
        if not Z.shape[1]:
            Z=np.zeros((n,1))
        # Right multiplication by a real isometry redistributes large
        # entries without changing the exact Gram matrix before rounding.
        for width in sorted({r,n}):
            U=la.qr(rng.standard_normal((width,r)),mode='economic')[0]
            F=Z@U.T
            if np.max(np.abs(F))<1.99:
                break
        result['F%d'%k]=packed(F,30)
        norm2+=np.sum(d[keep]**2)
        print('factor',k,F.shape,'max',float(abs(F).max()),flush=True)
    print('candidate Frobenius norm',norm2**0.5,flush=True)
    with out.open('wb') as stream:
        np.savez_compressed(stream,**result)
    print('Saved',out,'bytes',out.stat().st_size,flush=True)
    print('Run check.py --factors on this output before trusting it.')

def run(work,args):
    if not args.pack_only:
        os.environ['THREADS']=str(args.threads)
        for script,extra in [('setup5.py',[]),('iterate.py',[str(args.iterations)])]:
            subprocess.run([sys.executable,'-B','-u',str(here/'search'/script),*extra],
                           cwd=work,check=True)
    pack(work,args.out)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,default=here/'proposal.npz')
    p.add_argument('--threads',type=int,default=6)
    p.add_argument('--iterations',type=int,default=260)
    p.add_argument('--work-dir',type=Path)
    p.add_argument('--pack-only',action='store_true',help='Use existing base.npz and candidate.npy')
    args=p.parse_args()
    if args.out.resolve()==(here/'cycles.npz').resolve():
        p.error('Use a separate output name to preserve the certified arrays')
    if args.work_dir:
        args.work_dir.mkdir(parents=True,exist_ok=True)
        run(args.work_dir.resolve(),args)
    else:
        if args.pack_only:
            p.error('--pack-only needs --work-dir')
        with tempfile.TemporaryDirectory() as tmp:
            run(Path(tmp),args)
