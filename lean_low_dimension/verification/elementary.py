"""Exact checks from Part A of the supplied five_qubit_checks.py.
Uses NumPy integer arrays for finite sums. Floats are only used for display.
The optional floating diagnostics in the source script are omitted.
"""
import itertools, sys, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from math import comb, factorial, prod
import numpy as np


ok_all = True
def check(name, cond, detail=""):
    global ok_all
    ok_all &= bool(cond)
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""), flush=True)

HALF = 3                                   # 1/2 in F_5
def inv5(a): return pow(int(a) % 5, -1, 5)
ALPHA = [0, -1, 1, 0, -1, 1]               # the coefficients (34) of the Letter
BETA = [1, 2, -2, -1, -2, 2]
EPS = [1, -1, -1, 1, -1, -1]               # the signs in Table 1 of the Supplemental Material
VP = {0: (0, 1), 1: (1, 4), 2: (1, 3), 3: (1, 0), 4: (1, 2), 5: (1, 1)}       # (v,p) for (j - i) mod 6
def jexp(i, y, h):
    """exponent e with sqrt(5) <y|J^i|h> = omega^e for i = 1, 2, 4, 5 (Table 1 of the Supplemental Material)"""
    return {1: 2*(y*y + y*h + h*h), 2: -2*(y*y - y*h + h*h), 4: 2*(y*y - y*h + h*h), 5: -2*(y*y + y*h + h*h)}[i] % 5
def Dmat(i, j, c):
    return np.array([[-ALPHA[i] - ALPHA[j], c*BETA[i] + 2*BETA[j]], [2*c*BETA[i] + BETA[j], -c*c*ALPHA[i] - ALPHA[j]]]) % 5
def rank5(D):
    D = np.array(D) % 5
    if not D.any(): return 0
    return 2 if (D[0, 0]*D[1, 1] - D[0, 1]*D[1, 0]) % 5 else 1
def decoder_data(i, j):
    """(v, p, delta, eta) for the flags i, j: delta in ker D_ij(2)^T, eta = grad q(delta)"""
    v, p = VP[(j - i) % 6]
    delta = (v, ((p + ALPHA[j]*v)*inv5(BETA[j])) % 5)
    q11, q12, q22 = (ALPHA[i] - ALPHA[j]*HALF) % 5, (2*BETA[i] + BETA[j]) % 5, (ALPHA[j] - 2*ALPHA[i]) % 5
    eta = ((2*q11*delta[0] + q12*delta[1]) % 5, (q12*delta[0] + 2*q22*delta[1]) % 5)
    return v, p, delta, eta

# ---- matrices with entries in Z[omega]: integer arrays (n, m, 5); an element is zero iff its five coefficients agree
def zmul(A, B):
    C = np.zeros((A.shape[0], B.shape[1], 5), dtype=object)
    for a in range(5):
        for b in range(5): C[:, :, (a + b) % 5] += A[:, :, a].dot(B[:, :, b])
    return C
def zdag(A):
    B = np.zeros((A.shape[1], A.shape[0], 5), dtype=object)
    for a in range(5): B[:, :, (-a) % 5] = A[:, :, a].T
    return B
def zis_zero(A): return all((A[:, :, a] == A[:, :, 0]).all() for a in range(1, 5))
def zeye(n):
    A = np.zeros((n, n, 5), dtype=object); A[np.arange(n), np.arange(n), 0] = 1; return A
def zscale(c, M):
    """multiplication with the element sum_a c[a] omega^a"""
    out = np.zeros(M.shape, dtype=object)
    for a in range(5):
        for b in range(5): out[:, :, (a + b) % 5] += c[a]*M[:, :, b]
    return out
def zweyl(q, p):
    A = np.zeros((5, 5, 5), dtype=object)
    for z in range(5): A[(z + q) % 5, z, (p*(z + q*HALF)) % 5] = 1
    return A
def zkron(A, B):
    n, m = A.shape[0], B.shape[0]; C = np.zeros((n*m, n*m, 5), dtype=object)
    for a in range(5):
        for b in range(5): C[:, :, (a + b) % 5] += np.kron(A[:, :, a], B[:, :, b])
    return C
SQRT5 = [1, 2, 0, 0, 2]                    # sqrt(5) = 1 + 2 omega + 2 omega^4 (Gauss sum)
def zgate(i):
    """the matrix sqrt(d_i) J^i with entries in Z[omega], d_i = 1 for i = 0, 3 and d_i = 5 otherwise"""
    A = np.zeros((5, 5, 5), dtype=object)
    for y in range(5):
        if i == 0: A[y, y, 0] = 1
        elif i == 3: A[y, (-y) % 5, 0] = 1
        else:
            for h in range(5): A[y, h, jexp(i, y, h)] = 1
    return A
def qentries(i, y):
    """list of (h, e) with sqrt(d_i) <y|J^i|h> = omega^e"""
    if i == 0: return [(y, 0)]
    if i == 3: return [((-y) % 5, 0)]
    return [(h, jexp(i, y, h)) for h in range(5)]
def amplitudes(i, j, phase):
    """H = 25 sqrt(d_i d_j) x amplitudes of (U_i x U_j) Psi; rows: retained labels (b,b'), columns: discarded (u,u').
    phase(r,h,t,k) is the exponent of omega in the input (None if the amplitude vanishes)."""
    H = np.zeros((25, 25, 5), dtype=object)
    for b, u, b2, u2 in itertools.product(range(5), repeat=4):
        r, y = (b + u) % 5, (b + 2*u) % 5            # first copy:  |r,h> -> J^i on h -> |2r-y>_B |y-r>_E
        t, y2 = (b2 + u2) % 5, (b2 + 2*u2) % 5       # second copy: |t,k> -> J^j on k -> |2t-y'>_B' |y'-t>_E'
        for h, e1 in qentries(i, y):
            for k, e3 in qentries(j, y2):
                ph = phase(r, h, t, k)
                if ph is not None: H[5*b + b2, 5*u + u2, (ph + e1 + e3) % 5] += 1
    return H
def dfac(i): return 1 if i in (0, 3) else 5

# ============================================================================= Part A: exact arithmetic
def part_A1():
    print("A1. The gate J, the Gauss sums and the determinant")
    g1 = np.zeros((1, 1, 5), dtype=object); g1[0, 0, :] = SQRT5
    A = [zgate(i) for i in range(6)]
    check("s = 1 + 2 omega + 2 omega^4 satisfies s^2 = 5; (sqrt5 J)^2 = s (sqrt5 J^2), (sqrt5 J)^3 = 5 s J^3 with the reflection J^3",
          zis_zero(zmul(g1, g1) - 5*zeye(1)) and zis_zero(zmul(A[1], A[1]) - zscale(SQRT5, A[2])) and zis_zero(zmul(zmul(A[1], A[1]), A[1]) - 5*zscale(SQRT5, A[3])))
    check("the powers of J: J^4 = J^3 J, J^5 = J^3 J^2 = J^dagger, and J^6 = 1",
          zis_zero(zmul(A[3], A[1]) - A[4]) and zis_zero(zmul(A[3], A[2]) - A[5]) and zis_zero(zdag(A[1]) - A[5]) and zis_zero(zmul(A[3], A[3]) - zeye(5)))
    good = True
    for i in range(6):
        for c in range(1, 5):
            for y in range(5):
                for t in range(5):
                    lhs = [0]*5
                    for h, e in qentries(i, y): lhs[(e + c*h*t) % 5] += 1
                    k = (ALPHA[i]*(y*y - c*c*t*t*HALF) + c*BETA[i]*y*t) % 5
                    rhs = [0]*5
                    if dfac(i) == 1: rhs[k] = EPS[i]
                    else:
                        for a in range(5): rhs[(a + k) % 5] += EPS[i]*SQRT5[a]         # sqrt5 x (sum over h of <y|J^i|h> omega^{cht})
                    diff = [lhs[a] - rhs[a] for a in range(5)]
                    good &= all(d == diff[0] for d in diff)
    check("Gauss sums (Lemma 2): sum_h <y|J^i|h> omega^{cht} = eps_i omega^{alpha_i(y^2 - c^2 t^2/2) + c beta_i y t} for all i, c, y, t", good)
    check("alpha_i^2 - 2 beta_i^2 = -2 for all i", all((ALPHA[i]**2 - 2*BETA[i]**2 + 2) % 5 == 0 for i in range(6)))
    good = all((int(Dmat(i, j, c)[0, 0]*Dmat(i, j, c)[1, 1] - Dmat(i, j, c)[0, 1]*Dmat(i, j, c)[1, 0]) - (1 + c*c)*(ALPHA[i]*ALPHA[j] - 2)) % 5 == 0
               for i in range(6) for j in range(6) for c in range(1, 5))
    check("det D_ij(c) = (1 + c^2)(alpha_i alpha_j - 2) for all i, j, c", good)
    ranks = {c: Counter(rank5(Dmat(i, j, c)) for i in range(6) for j in range(6)) for c in range(1, 5)}
    check("D_ij(c) has rank one for all 36 pairs iff c = +-2, and rank two for c = +-1",
          ranks[2] == Counter({1: 36}) and ranks[3] == Counter({1: 36}) and ranks[1] == Counter({2: 36}) and ranks[4] == Counter({2: 36}))
    good = good2 = True; funcs = Counter()
    for i in range(6):
        for j in range(6):
            v, p, delta, eta = decoder_data(i, j); D = Dmat(i, j, 2)
            good &= ((D.T @ np.array(delta)) % 5 == 0).all() and (eta[0] - p*HALF) % 5 == 0 and (v, p) != (0, 0)
            good &= all((-(n + ALPHA[j]*m)*delta[0] + BETA[j]*m*delta[1] - (p*m - v*n)) % 5 == 0 for m in range(5) for n in range(5))
            good2 &= (delta[0], eta[0]) != (0, 0) and (delta[1], eta[1]) != (0, 0)
            funcs[(v, p)] += 1
    check("the table of (v,p): delta = (v,(p+alpha_j v)/beta_j) in ker D^T, eta_1 = p/2, -lambda.delta = pm - vn (36 pairs)", good)
    check("both Weyl operators W(delta_1,eta_1), W(delta_2,eta_2) differ from the identity; each (v,p) occurs for six pairs",
          good2 and set(funcs.values()) == {6} and len(funcs) == 6)
    check("i = j = 0: delta = (0,1), eta = (3,0)", decoder_data(0, 0)[2:] == ((0, 1), (3, 0)))

def part_A2():
    print("A2. Two-copy outputs in exact arithmetic")
    t0 = time.time(); n_flat = n_dec = n_flat3 = 0; n_mixed = {1: 0, 4: 0}
    for i in range(6):
        for j in range(6):
            d = 625*dfac(i)*dfac(j)
            v, p, delta, eta = decoder_data(i, j)
            A = zkron(zweyl(delta[0], eta[0]), zweyl(delta[1], eta[1]))
            Apow = [zeye(25)]
            for a in range(1, 5): Apow.append(zmul(Apow[-1], A))
            for m in range(5):
                for n in range(5):
                    H = amplitudes(i, j, lambda r, h, t, k: (r*k + 2*h*t + n*r - m*k) % 5)
                    R = zmul(H, zdag(H))
                    if m == 0 and n == 0:
                        tr = np.array([sum(R[x, x, a] for x in range(25)) for a in range(5)], dtype=object); tr[0] -= d
                        n_flat += bool(all(tr[a] == tr[0] for a in range(5)) and zis_zero(5*zmul(R, R) - d*R))
                    rhs = np.zeros((25, 25, 5), dtype=object)
                    for a in range(5): rhs += np.roll(Apow[a], (-a*(p*m - v*n)) % 5, axis=2)
                    n_dec += bool(zis_zero(R - (d//25)*rhs))
            H = amplitudes(i, j, lambda r, h, t, k: (r*k + 3*h*t) % 5); R = zmul(H, zdag(H))
            n_flat3 += bool(zis_zero(5*zmul(R, R) - d*R) and not zis_zero(25*R - d*zeye(25)))
            for c in (1, 4):
                H = amplitudes(i, j, lambda r, h, t, k: (r*k + c*h*t) % 5); R = zmul(H, zdag(H))
                n_mixed[c] += bool(zis_zero(25*R - d*zeye(25)))
    check("c = 2: Tr rho = 1 and 5 rho^2 = rho (flat of rank five) for the output of Omega_2", n_flat == 36, f"{n_flat} of 36 pairs of flags")
    check("c = 2: rho = (1/25) sum_a omega^{-a(pm-vn)} A^a = Pi_{pm-vn}(A)/5", n_dec == 900, f"{n_dec} of 900 combinations  ({time.time()-t0:.0f}s)")
    check("c = -2: flat of rank five; c = +-1: maximally mixed", n_flat3 == 36 and n_mixed[1] == 36 and n_mixed[4] == 36,
          f"{n_flat3}, {n_mixed[1]}, {n_mixed[4]} of 36 pairs")
    pure = mixed = 0; where = True
    for i in range(6):
        for j in range(6):
            d = 25*dfac(i)*dfac(j)
            H = amplitudes(i, j, lambda r, h, t, k: 0 if (r == t and h == k) else None)
            R = zmul(H, zdag(H))
            is_mixed = zis_zero(25*R - d*zeye(25)); is_pure = zis_zero(zmul(R, R) - d*R) and not is_mixed
            pure += is_pure; mixed += is_mixed; where &= (is_pure == ((i + j) % 6 == 0))
    check("ordinary maximally entangled input: pure for i + j = 0 mod 6, maximally mixed otherwise", pure == 6 and mixed == 30 and where,
          f"{pure} pure, {mixed} maximally mixed")

AK = {2: Fr(103384, 10**4), 3: Fr(-18289, 10**3), 4: Fr(175592, 10**4), 5: Fr(-65336, 10**4)}        # the coefficients a_k in (22)
CONST = Fr(3075, 10**3)
BOUND = Fr(2269711, 10**6)
def h_poly(z): return CONST - sum(AK[k]*z**(k - 1) for k in AK)
def hprime(z): return -sum(AK[k]*(k - 1)*z**(k - 2) for k in AK)
def r_poly(z): return 1 + z*hprime(z)
def log_enclosure(x, terms=24):
    v = Fr(x - 1, x + 1); s = sum(2*v**(2*j + 1)/(2*j + 1) for j in range(terms))
    return s, s + 2*v**(2*terms + 1)/((2*terms + 1)*(1 - v*v))

def part_A3():
    print("A3. The scalar inequality h(z) <= -ln z")
    check("h(1) = 0, r(0) = 1, r(1) = 0.6964, and r(z) = 1 - 10.3384 z + 36.578 z^2 - 52.6776 z^3 + 26.1344 z^4",
          h_poly(Fr(1)) == 0 and r_poly(Fr(0)) == 1 and r_poly(Fr(1)) == Fr(6964, 10**4) and
          [-AK[2], -2*AK[3], -3*AK[4], -4*AK[5]] == [Fr(-103384, 10**4), Fr(36578, 10**3), Fr(-526776, 10**4), Fr(261344, 10**4)])
    rows = [(Fr(215430, 10**6), Fr(215431, 10**6), (Fr(14, 100), Fr(15, 100)), (Fr(-73, 100), Fr(-72, 100)), Fr(-464, 100), -8),
            (Fr(560895, 10**6), Fr(560896, 10**6), (Fr(9, 100), Fr(10, 100)), (Fr(-48, 100), Fr(-47, 100)), Fr(-178, 100), -19)]
    good = True; vals = []
    for l, u, rl, ru, hb, fb in rows:
        hp = -AK[2] + (-2*AK[3])*u + (-3*AK[4])*l*l + (-4*AK[5])*u**3          # u in the positive terms, l in the negative terms
        v = (1 - u)/(1 + u); L20 = 2*sum(v**(2*j + 1)/(2*j + 1) for j in range(20))
        val = (h_poly(l) - L20)*10**6
        good &= rl[0] < r_poly(l)*10**6 < rl[1] and ru[0] < r_poly(u)*10**6 < ru[1] and hp <= hb and val <= fb
        vals.append(float(val))
    check("the table of rational bounds: enclosures of r(l), r(u), the bounds for h' and for 10^6 [h(l) - L_20(v)]", good,
          f"10^6 [h(l) - L_20(v)] = {vals[0]:.3f}, {vals[1]:.3f}")
    # Sturm sequence of r (coefficients in descending powers)
    def polydiv_rem(n, d):
        n = n[:]
        while len(n) >= len(d):
            c = n[0]/d[0]
            for k in range(len(d)): n[k] -= c*d[k]
            n.pop(0)
        while n and n[0] == 0: n.pop(0)
        return n
    p0 = [-4*AK[5], -3*AK[4], -2*AK[3], -AK[2], Fr(1)]; seq = [p0, [4*p0[0], 3*p0[1], 2*p0[2], p0[3]]]
    while True:
        rem = polydiv_rem(seq[-2], seq[-1])
        if not rem: break
        seq.append([-x for x in rem])
    def ev(p, x):
        s = Fr(0)
        for c in p: s = s*x + c
        return s
    def changes(x):
        vv = [ev(p, x) for p in seq]; vv = [w for w in vv if w != 0]
        return sum(1 for k in range(len(vv) - 1) if (vv[k] > 0) != (vv[k + 1] > 0))
    cnt = lambda lo, hi: changes(lo) - changes(hi)
    (l1, u1), (l2, u2) = rows[0][:2], rows[1][:2]
    check("Sturm sequence: r has exactly four roots in (0,1): one in each interval, one between them, one between the second and 1",
          cnt(Fr(0), Fr(1)) == 4 and cnt(Fr(0), l1) == 0 and cnt(l1, u1) == 1 and cnt(u1, l2) == 1 and cnt(l2, u2) == 1 and cnt(u2, Fr(1)) == 1)

def part_A4():
    print("A4. Numerical constants of Theorem 1")
    l5, l2 = log_enclosure(5), log_enclosure(2)
    check("0.69314718 < ln 2 < 0.69314719 and 1.60943791 < ln 5 < 1.60943792",
          Fr(160943791, 10**8) < l5[0] and l5[1] < Fr(160943792, 10**8) and Fr(69314718, 10**8) < l2[0] and l2[1] < Fr(69314719, 10**8))
    s1 = CONST - BOUND
    check("s_1 >= 3.075 - 2.269711 = 0.805289 > (1/2) ln 5", s1 == Fr(805289, 10**6) and s1 > l5[1]/2, f"(1/2) ln 5 < {float(l5[1]/2):.6f}")
    gap = 2*s1 - l5[1]
    check("2 s_1 - s_2 > 0.001140 nats, which is more than 0.001644 bits", 2*s1 == Fr(1610578, 10**6) and gap > Fr(1140, 10**6) and gap/l2[1] > Fr(1644, 10**6),
          f"{float(gap):.7f} nats, {float(gap/l2[1]):.7f} bits")
    check("chi_max < 1.160142 bits and (1/2) log_2 5 > 1.160964", (l5[1] - s1)/l2[0] < Fr(1160142, 10**6) and l5[0]/(2*l2[1]) > Fr(1160964, 10**6),
          f"{float((l5[1] - s1)/l2[0]):.7f}, {float(l5[0]/(2*l2[1])):.7f}")
    check("capacity gap > 0.000822 bits per channel use", l5[0]/(2*l2[1]) - (l5[1] - s1)/l2[0] > Fr(822, 10**6))
    check("threshold for the flag average of g: 3.075 - (1/2) ln 5 > 2.270281 > 2.269711", CONST - l5[1]/2 > Fr(2270281, 10**6) > BOUND)
    check("ln(15/7) < (1/2) ln 5 (purity bound)", 15**2 < 5*7**2)
    db_upper=(2*l5[1]-5*log_enclosure(Fr(149,125))[0])/6
    check("D_b(1/6 || 1/150)/150 < 0.0027", db_upper/150 < Fr(27,10000))

def part_A5():
    print("A5. Error bounds of the verification section and dimension counts")
    u = Fr(1, 2**48); f = 30*195*u; e0 = Fr(1001, 1000)
    dM = f*(1 + f)**2 + 53*(2*f + f*f) + (2 + f)*195*u + 195*u
    e1 = (800*e0 + 400)*u; l1 = (50*e0*e0 + 25*(e0 + 1))*u; g0 = 1800*u
    dA = 501*l1 + Fr(1003, 1000)*g0 + 819*u
    dXi = Fr(1002, 1000)**2*dA + 503*(2*e0 + e1)*e1 + (400*Fr(1002, 1000) + 195)*u
    tot = dM + dXi + 390*Fr(1, 2**35) + 196*u
    check("delta_M + delta_Xi + 390 2^-35 + 196 u <= 18064e-12 < 1e-6", tot <= Fr(18064, 10**12), f"{float(tot):.6e}")
    check("auxiliary inequalities: sqrt2 (625/32 + 1/2) < 30, 1 + 819 (2^-22 + u) < 1.001^2, sqrt(819 195) < 400, sum |a_k| = 52.7202 < 53, 501 1.001^2 < 503",
          2*(Fr(625, 32) + Fr(1, 2))**2 < 900 and 1 + 819*(Fr(1, 2**22) + u) < e0*e0 and 819*195 < 400**2
          and sum(abs(x) for x in AK.values()) == Fr(527202, 10**4) and 501*e0*e0 < 503)
    check("53 sqrt(600) 2^52 and 625 sqrt(600/5^5) 2^52 (plus 625 half units) are below 2^63", 53**2*600*2**104 < (2**63 - 625)**2 and 625**2*600*2**104 < 5**5*(2**63 - 625)**2)
    check("t + 1e-6 = 2.269711 for t = 2.26971", Fr(226971, 10**5) + Fr(1, 10**6) == BOUND)
    check("dim Sym^5(C^25) = 118755, (118755 + 624*5)/625 = 195, (118755 - 5)/625 = 190, C(28,4)/25 = 819, 10 + 20 + 30 + 24 = 84 cycles",
          comb(29, 5) == 118755 and (118755 + 624*5) == 195*625 and (118755 - 5) == 190*625 and comb(28, 4) == 819*25)


def run():
    part_A1()
    part_A2()
    part_A3()
    part_A4()
    part_A5()
    if not ok_all:
        raise ArithmeticError('Elementary check failed')

if __name__ == "__main__":
    run()
