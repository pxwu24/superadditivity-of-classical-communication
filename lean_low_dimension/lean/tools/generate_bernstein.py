"""Generate integer polynomial identities for Lean's ring tactic.
No Python calculation is needed when verifying the result.
"""
from fractions import Fraction as F
from math import lcm, comb
from pathlib import Path

class Hom(list):
    def __add__(self, q):
        if q == 0:
            return self
        assert len(self) == len(q)
        return Hom(a+b for a,b in zip(self,q))
    __radd__ = __add__
    def __mul__(self,q):
        if isinstance(q,int):
            return Hom(a*q for a in self)
        l = Hom([0]*(len(self)+len(q)-1))
        for i,a in enumerate(self):
            for j,b in enumerate(q):
                l[i+j] += a*b
        return l
    __rmul__ = __mul__
    def __pow__(self,k):
        return self*(self**(k-1)) if k else Hom([1])
    def __sub__(self,q):
        return self + q*(-1)

def H(k):
    return sum(F(1,j) for j in range(1,k+1))
def D(a,d):
    return sum(comb(8,j)**2*a**j*d**(8-j) for j in range(9))
def N(a,d):
    return sum(int(840*comb(8,j)**2*(H(8-j)-H(j)))*a**j*d**(8-j) for j in range(9))
def expand(n,m,lo,hi):
    x,y=zip(*[(u/(n+m),(1-n*u/(n+m))/m) for u in (lo,hi)])
    denom=lcm(*(a.denominator for a in x+y))
    a,b,d=Hom(int(p*denom) for p in x), Hom(int(p*denom) for p in y), Hom([denom]*2)
    p2,p3,p4,p5=(n*a**k + m*b**k for k in (2,3,4,5))
    g=75787*d**3*p2-127580*d**2*p3+76641*d*p4+58795*d*p2**2+29267*p5-84425*p2*p3
    c=5000*d**4*(n*a*N(a,d)*D(b,d)+m*b*N(b,d)*D(a,d))+(210*g-21*284849*d**5)*D(a,d)*D(b,d)
    assert len(c)==22 and min(c)>0
    return a,b,d,c

def intervals():
    cuts={(2,1):F(5727,10000), (3,1):F(6608,10000)}
    for n in range(1,5):
        for m in range(1,6-n):
            knots=[F(0), *([cuts[n,m]] if (n,m) in cuts else []), F(1)]
            for key,(lo,hi) in enumerate(zip(knots,knots[1:])):
                yield n,m,key,lo,hi

def form(a):
    return f'({a[0]}*s + {a[1]}*t)'
def cert(n,m,key,lo,hi):
    a,b,d,c=expand(n,m,lo,hi)
    name=f'cert_{n}{m}{key}'
    lhs=f'Ch {n} {m} {form(a)} {form(b)} {form(d)}'
    rhs=' +\n      '.join(f'{z}*s^{21-i}*t^{i}' for i,z in enumerate(c))
    return f"""
/-- Interval [{lo}, {hi}] for the scaled position ({n}+{m}) x. -/
theorem {name} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ {lhs} := by
  have h : {lhs} =
      {rhs} := by
    unfold Ch Gh Nh Dh
    ring
  rw [h]
  positivity
"""

pre="""import FiveQubit.BernsteinDefs

/-! Each identity in this file is independently rechecked by ring.
The displayed integral coefficients are the Bernstein coefficients
multiplied by the corresponding binomial factors and the positive
scale in Ch_scale. The variables s,t denote homogeneous weights. -/

namespace FiveQubit.Bernstein
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
"""

if __name__ == '__main__':
    cases=list(intervals())
    dest=Path(__file__).resolve().parents[1]/'FiveQubit'
    (dest/'BernsteinCert.lean').write_text(
        pre+''.join(cert(*x) for x in cases)+'\nend FiveQubit.Bernstein\n', encoding='utf-8')

