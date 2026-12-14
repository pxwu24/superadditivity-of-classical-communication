"""Exact, feasible rank-one lower witness for the moment objective.

Unnormalised vector entry 5*r+h is a+b*omega for the integer pair below.
We never divide by its squared norm N. A comparison to t is made after
multiplying by 6*(5*N)^5 > 0. All operations use Python integers.
"""
import numpy as np
from elementary import qentries, dfac, zmul, zdag, AK

digits = [
    [-422481,-1262512], [-666000,-621342], [-344091,759609], [-698812,233822], [1044609,-4040274],
    [2477692,-786456], [-1867710,1182090], [1199271,-1790987], [-233361,-1234348], [-1023830,-1651597],
    [1848083,-1049797], [-1137138,1884880], [-786456,-1991636], [1023830,1651596], [1378573,-233361],
    [125374,682124], [-621342,1050010], [422481,1262511], [3394669,1044610], [-576398,-198069],
    [-490306,3463873], [1,0], [-3160849,-490307], [143555,-967559], [-454430,-686704],
]

def convolution(a,b):
    return np.array([sum(a[j]*b[(i-j)%5] for j in range(5)) for i in range(5)],dtype=object)

def sign(x):
    # 4*sum x_j omega^j = A + B sqrt(5) if real
    assert x[1]==x[4] and x[2]==x[3]
    A,B=4*x[0]-sum(x[1:]),x[1]+x[4]-x[2]-x[3]
    z=A if A*A>5*B*B else B
    return (z>0)-(z<0)

def run():
    entries=np.array([v+[0,0,0] for v in digits],dtype=object)
    assert entries.shape==(25,5)
    N=sum(convolution(v,v[[0,4,3,2,1]]) for v in entries)
    assert sign(N)==1
    powers=[np.array([1,0,0,0,0],dtype=object)]
    for i in range(5):
        powers.append(convolution(powers[-1],5*N))
    total=np.zeros(5,dtype=object)
    for flag in range(6):
        H=np.zeros((5,5,5),dtype=object)
        for b in range(5):
            for u in range(5):
                r,y=(b+u)%5,(b+2*u)%5
                for h,e in qentries(flag,y):
                    H[b,u]+=np.roll(entries[5*r+h],int(e))
        # R = (5 N) sigma_i. Each trace contributes its missing powers.
        R=zmul(H,zdag(H))*(5//dfac(flag))
        assert np.array_equal(np.trace(R)-5*N, np.full(5,(np.trace(R)-5*N)[0],dtype=object))
        P=R
        for k in range(2,6):
            P=zmul(P,R)
            weight=AK[k]*10000
            assert weight.denominator==1
            total+=weight.numerator*convolution(np.trace(P),powers[5-k])
    # 2.26968158 < Tr(M X) < 2.26968159
    assert sign(total*10000-6*226968158*powers[5])==1
    assert sign(total*10000-6*226968159*powers[5])==-1
    print('Product input, exact cyclotomic comparison: 2.26968158 < value < 2.26968159')
    assert 226971100-226968158==2942
    print('If SDP upper bound holds, relaxation gap < 0.00002942.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run()
