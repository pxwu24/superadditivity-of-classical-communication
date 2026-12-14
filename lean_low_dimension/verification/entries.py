"""Exact initial-sector entries for the single-copy quintic.

All enumeration and phase counts use bounded integer arrays.  All radical
calculations use unbounded Python integers and math.isqrt.  There are no
floating operations, root tables of approximate values, or BLAS products.
The returned (..., 2) int64 arrays represent real/imaginary numerators
with denominator q = 2**48. Rounding is to nearest, ties away from zero.

For integral phase bins n[0:5] write Z = sum_k n[k] zeta**k. Then
    4 Re Z = a + b sqrt(5)
    4 Im Z = c sqrt(10 + 2 sqrt(5)) + d sqrt(10 - 2 sqrt(5)).
Squaring puts BOTH components in the same quadratic field. For the
scaled number sqrt(num/den)*Z, the square of twice the absolute grid
coordinate is q**2*num*(A+B sqrt(5))/(4*den), where A+B sqrt(5) is
the square of the corresponding quantity above.  To get its exact
floor, first floor the integer multiple of sqrt(5) in the numerator,
then perform integer division.  The floor of its square root equals the
integer square root of that floor. Rounding with the exact sign gives
absolute component error <= 1/(2*q), including near cancellations.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import isqrt
from operator import index

import numpy as np

q = 1 << 48
if not __debug__:
    raise RuntimeError("enable Python assertions")


def _sign(a, b):
    """Exact sign of a + b sqrt(5) for integral a and b."""
    dominant = a if a*a > 5*b*b else b
    return (dominant > 0) - (dominant < 0)


def _nearest(s, A, B, num, den):
    if s == 0 or num == 0:
        return 0
    N = num << 96
    C = N*B
    T = isqrt(5*C*C)
    # A nonzero integer multiple of sqrt(5) is irrational.
    floor_radical = T if C >= 0 else -T-1
    floor_square = (N*A + floor_radical) // (4*den)
    return s*((isqrt(floor_square)+1)//2)


@lru_cache(maxsize=65536)
def _grid(n0, n1, n2, n3, n4, num, den):
    # Callers convert all seven arguments to unbounded Python integers.
    a = 4*n0 - n1 - n4 - n2 - n3
    b = n1 + n4 - n2 - n3
    c = n1 - n4
    d = n2 - n3
    real = _nearest(_sign(a,b), a*a+5*b*b, 2*a*b, num, den)
    # Compare the squared magnitudes of the two signed imaginary terms.
    c2, d2 = c*c, d*d
    larger = c if _sign(10*(c2-d2), 2*(c2+d2)) > 0 else d
    imag = _nearest((larger>0)-(larger<0), 10*(c2+d2),
                    2*(c2-d2)+8*c*d, num, den)
    return real, imag


def root_grid(exp, num, den):
    """Nearest int pair to q*zeta**exp*sqrt(num/den), ties away from zero."""
    num, den = index(num), index(den)
    if num < 0 or den <= 0:
        raise ValueError("expected num >= 0 and den > 0")
    n = [0]*5
    n[index(exp) % 5] = 1
    return _grid(*n, num, den)


_pair = np.array(list(product(range(5), repeat=2)), dtype=np.int64)
_trans = ((_pair[None,:,0] + _pair[:,None,0]) % 5 * 5
          + (_pair[None,:,1] + _pair[:,None,1]) % 5)
_coeff = (103384, -182890, 175592, 0, -65336, 0)
_perms = np.array(list(permutations(range(5))), dtype=np.int64)
_cycles = np.array([[1,0,2,3,4], [1,2,0,3,4], [1,2,3,0,4],
                    [1,0,3,2,4], [1,2,3,4,0], [1,2,0,4,3]], dtype=np.int64)
_hs = np.array(list(product(range(5), repeat=4)), dtype=np.int64)
_pow25 = np.array([25**i for i in range(4,-1,-1)], dtype=np.int64)
_mass = 120*sum(abs(c) for c in _coeff)
assert _mass*3000 < 2**38


def _code(x):
    # Base-25 encoding is injective. All values are < 25**5.
    return np.einsum('...j,j->...', np.sort(x,axis=-1), _pow25, optimize=False)


@lru_cache(None)
def _all():
    x = np.array(list(combinations_with_replacement(range(25),5)), dtype=np.int64)
    totals = _pair[x].sum(axis=1) % 5
    return x, totals[:,0]*5 + totals[:,1]


@lru_cache(None)
def _canonical(ar, ah):
    x, totals = _all()
    x = x[totals == 5*ar+ah]
    codes = _code(_trans[:,x])
    return x[codes.min(axis=0) == codes[0]]


@lru_cache(None)
def _reps(ar, ah, br, bh):
    x = _canonical(ar, ah)
    codes = _code(_trans[:,x])
    bad = (_pair[:,0]*br + _pair[:,1]*bh) % 5 != 0
    return x[~(codes[bad] == codes[0]).any(axis=0)]


def _orbit_size(x):
    factors = 1 + np.tril(x[:,:,None] == x[:,None,:], -1).sum(axis=2)
    codes = _code(_trans[:,x])
    stab = (codes == codes[0]).sum(axis=0)
    den = factors.prod(axis=1)*stab
    assert (3000 % den == 0).all()
    return 3000 // den


class _Sector:
    def __init__(self, x, b):
        self.x = np.asarray(x, dtype=np.int64)
        self.n = len(self.x)
        assert self.n in (190,195) and self.x.shape == (self.n,5)
        self.size = _orbit_size(self.x)
        br, bh = map(index,b)
        self.cphase = (-_pair[:,0]*br - _pair[:,1]*bh) % 5
        allcodes = _code(_trans[:,self.x]).ravel()
        self.order = allcodes.argsort()
        self.codes = allcodes[self.order]

    def collect(self, strings, phases, src):
        # Keep only translated multisets present at the target frequency.
        # Stabilizer compatibility ensures that any duplicate target codes
        # have the same phase. A phase bin counts at most 625 samples.
        codes = _code(strings)
        idx = np.minimum(np.searchsorted(self.codes,codes), len(self.codes)-1)
        good = self.codes[idx] == codes
        loc = self.order[idx]
        c, j = loc // self.n, loc % self.n
        i = np.arange(src.n,dtype=np.int64)[:,None]
        key = (j*src.n+i)*5 + (phases+self.cphase[c]) % 5
        values = np.bincount(key[good], minlength=self.n*src.n*5)
        return values.astype(np.int64,copy=False).reshape(self.n,src.n,5)


def _quantize(counts, src, dst, square_den):
    # The row-indexed target contributes the denominator and the column
    # source the numerator. Only entries with nonempty bins need radicals.
    rows, cols = np.nonzero(counts.any(axis=-1))
    result = np.zeros((dst.n,src.n,2), dtype=np.int64)
    if len(rows):
        bins = counts[rows,cols].tolist()
        nums = src.size[cols].tolist()
        dens = (dst.size[rows]*square_den).tolist()
        values = [_grid(*n,num,den) for n,num,den in zip(bins,nums,dens)]
        result[rows,cols] = np.asarray(values,dtype=np.int64)
    return result


def _flag_one(src):
    r, h = src.x // 5, src.x % 5
    y, d = (2*r-h) % 5, (h-r) % 5
    dop = d[:,_perms]
    total = np.zeros((src.n,src.n,5), dtype=np.int64)
    for c, pi in zip(_coeff,_cycles):
        yp = y[:,_perms[:,pi]]
        out = (yp+dop) % 5 * 5 + (yp+2*dop) % 5
        total += c*src.collect(out,0,src)
    # The maximum absolute bin sum is _mass. Check Hermiticity BEFORE
    # rounding in the cyclotomic ring: all five difference bins must agree.
    scaled = total * src.size[None,:,None]
    diff = scaled-scaled.transpose(1,0,2)[:,:,[0,4,3,2,1]]
    assert (diff == diff[:,:,:1]).all()
    M = _quantize(total,src,src,1200000**2)
    assert (M[:,:,0] == M[:,:,0].T).all() and (M[:,:,1] == -M[:,:,1].T).all()
    return M


@lru_cache(maxsize=64)
def _base(ar, ah, br, bh):
    s = _Sector(_reps(ar,ah,br,bh),(br,bh))
    return s, _flag_one(s)


@lru_cache(None)
def _outputs(ah1):
    j = np.column_stack((_hs,(ah1-_hs.sum(axis=1)) % 5))
    return j, (j*j).sum(axis=1)


def _rotation(src, dst, A, B, ah1):
    A, B, ah1 = index(A), index(B), index(ah1)
    assert (A*A-2*B*B) % 5 == 1 and 0 <= ah1 < 5
    A, B = A % 5, B % 5
    r, h = src.x // 5, src.x % 5
    if B == 0:
        counts = dst.collect(5*r[:,None,:] + (A*h[:,None,:]) % 5, 0, src)
        return _quantize(counts,src,dst,1)
    # With the total second coordinate fixed, only 625 terms remain.
    j, jj = _outputs(ah1)
    hj = np.einsum('ik,jk->ij',h,j,optimize=False)
    phases = ((2*hj - A*((h*h).sum(axis=1)[:,None]+jj[None,:]))
              * pow(2*B % 5,-1,5)) % 5
    counts = dst.collect(5*r[:,None,:]+j[None,:,:],phases,src)
    return _quantize(counts,src,dst,3125)

