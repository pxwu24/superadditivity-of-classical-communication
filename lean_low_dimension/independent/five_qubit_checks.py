#!/usr/bin/env python3
"""
five_qubit_checks.py -- independent checks for the Letter
"Low dimensional constructions to superadditivity of classical communication".

These checks were written independently of the verification programs that accompany the Letter
(directory "verification"); they do not read the dual solution cycles.npz.

Part A: exact arithmetic (integers and rational numbers only)
        A1 the gate J with entries in Z[omega], omega = exp(2 pi i/5): Table 1 of the Supplemental Material (the six
           powers of J), J^3 is the reflection, the Gauss sums of Lemma 2, the coefficients (34), the determinant (36)
           and the ranks of D_ij(c), the table of (v,p) with delta in ker D^T, eta_1 = p/2 and the symbol pm - vn;
        A2 the two-copy outputs with entries in Z[omega]: flat of rank five for c = +-2 and maximally mixed for
           c = +-1 (36 pairs of flags each), the identity rho = Pi_{pm-vn}(A)/5 for all 900 combinations of
           messages and pairs of flags, and the ordinary maximally entangled input (6 pure, 30 maximally mixed);
        A3 the scalar inequality h(z) <= -ln z: the quartic r, its four roots (Sturm sequence), and the table of
           rational bounds;
        A4 the numerical constants of Theorem 1 (rational enclosures of ln 2 and ln 5);
        A5 the arithmetic of the error bounds in the verification section and the dimension counts.
Part B: floating point tests of the structural statements
        B1 the gate J as (phase gate)(Fourier transform)(phase gate), Weyl operators, covariance;
        B2 the code space (dimension 25 in dimension 150), the channel N on the labeled levels, and the 60 Kraus
           operators K_{i,u} and K_{i,u} R of the five-qubit channel Phi in (4);
        B3 Proposition 1 for the example: the Gram matrix, Tr f(G_x), R(V_c), the twirl;
        B4 the 150 unitary errors and the identity (10), the code test, the Gram moments, the Knill-Laflamme
           defect, the input |0,0>;
        B5 two copies: the unitary V_c, decoding by separate measurements, surviving observables, preparation from
           Bell pairs, the ordinary maximally entangled input;
        B6 symmetry reduction of the SDP: sectors and their dimensions, the inclusion on a sector, the partial
           transpose, the action of the displacements on the cut (invariant dual operators, Lemma 9), and the
           vanishing of the blocks of the dual term between different sectors;
        B7 the SDP relaxation (Proposition 2) on small examples: the operator F of a random code, strict
           feasibility (Slater's condition), the symmetry identity, and the de Finetti estimate of the
           completeness bound.
Part C: numerical exploration by local optimization (floating point; these are not proofs)
        C1 smallest average output entropy found (compare with (1/2) ln 5 and with the proved bound 0.805289);
        C2 largest flag average of g found (compare with the proved bound 2.269711);
        C3 largest mean purity found (Knill-Laflamme defect).
The moment operator, the SDP of Lemma 1 and its dual are tested in five_qubit_sdp_check.py.

Run:  python3 five_qubit_checks.py        (numpy and scipy; about one minute)
"""
import itertools, sys, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from math import comb, factorial, prod
import numpy as np
from scipy.optimize import minimize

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
    zs = np.linspace(1e-6, 1, 2000001)[:-1]; hz = float(CONST) - sum(float(AK[k])*zs**(k - 1) for k in AK)
    Fz = hz + np.log(zs); roots = sorted(np.roots([float(c) for c in p0]).real)
    Fr_ = [float(CONST) - sum(float(AK[k])*z**(k - 1) for k in AK) + np.log(z) for z in roots]
    check("floating point cross-check: h(z) + ln z < 0 on a grid of (0,1); its interior maxima are about -1.3e-5 and -2.2e-5",
          Fz.max() < 0 and abs(Fr_[0] + 1.31e-5) < 2e-7 and abs(Fr_[2] + 2.15e-5) < 2e-7, f"roots of r: {', '.join(f'{z:.6f}' for z in roots)}")
    rng = np.random.default_rng(0); worst = np.inf
    for a in (0.05, 0.2, 0.5, 1, 3):
        for _ in range(20000):
            pr = rng.dirichlet(np.full(5, a)); q = pr[pr > 1e-300]
            worst = min(worst, -(q*np.log(q)).sum() - (float(CONST) - sum(float(AK[k])*(pr**k).sum() for k in AK)))
    check("100000 random spectra: S(sigma) >= 3.075 - g(sigma) (floating point cross-check)", worst >= -1e-12, f"min S - 3.075 + g = {worst:.2e}")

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
    check("ln(15/7) < (1/2) ln 5 (the purity bound falls short)", np.log(15/7) < float(l5[0]/2), f"{np.log(15/7):.4f} < {float(l5[0]/2):.4f}")
    db = (1/6)*np.log(25) + (5/6)*np.log((5/6)/(149/150))
    check("D_b(1/6 || 1/150)/150 < 0.0027", db/150 < 0.0027, f"{db/150:.5f}")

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

# ============================================================================= Part B: floating point
OM = np.exp(2j*np.pi/5)
def W(q, p):
    M = np.zeros((5, 5), complex)
    for z in range(5): M[(z + q) % 5, z] = OM**((p*(z + q*HALF)) % 5)
    return M
JG = np.array([[OM**((2*(y*y + y*h + h*h)) % 5) for h in range(5)] for y in range(5)])/np.sqrt(5)       # the gate J of the Letter
JP = [np.linalg.matrix_power(JG, i) for i in range(6)]
def linear_map(f):
    M = np.zeros((25, 25))
    for r in range(5):
        for y in range(5):
            b, u = f(r, y); M[5*(b % 5) + (u % 5), 5*r + y] = 1
    return M
U0 = linear_map(lambda r, y: (2*r - y, y - r))
U = [U0 @ np.kron(np.eye(5), JP[i]) for i in range(6)]
def sigma(i, x):
    A = (U[i] @ x).reshape(5, 5); return A @ A.conj().T
def entropy(rho):
    w = np.linalg.eigvalsh((rho + rho.conj().T)/2); w = w[w > 1e-13]; return float(-(w*np.log(w)).sum())
def gfun(rho):
    return sum(float(AK[k])*np.trace(np.linalg.matrix_power(rho, k)).real for k in AK)
def channel(rho):
    out = np.zeros((30, 30), complex)
    for i in range(6):
        out[5*i:5*i + 5, 5*i:5*i + 5] = np.einsum('aebe->ab', (U[i] @ rho @ U[i].conj().T).reshape(5, 5, 5, 5))/6
    return out
def rand_vec(rng, n=25):
    x = rng.standard_normal(n) + 1j*rng.standard_normal(n); return x/np.linalg.norm(x)
def rand_state(rng, n=25):
    Y = rng.standard_normal((n, n)) + 1j*rng.standard_normal((n, n)); rho = Y @ Y.conj().T; return rho/np.trace(rho)
FOUR = np.array([[OM**((y*k) % 5) for k in range(5)] for y in range(5)])/np.sqrt(5)                       # F: entries omega^{yk}/sqrt5
GPH = np.diag([OM**((HALF*h*h) % 5) for h in range(5)])                                                    # G|h> = omega^{h^2/2}|h>

def part_B1(rng):
    print("B1. The gate J and the Weyl operators")
    refl = np.eye(5)[[0, 4, 3, 2, 1]]
    F2 = np.array([[OM**((2*y*h) % 5) for h in range(5)] for y in range(5)])/np.sqrt(5)
    check("J = (phase gate)^-1 (Fourier transform with entries omega^{2yh}/sqrt5) (phase gate)^-1; J is unitary and symmetric",
          np.allclose(GPH.conj() @ F2 @ GPH.conj(), JG) and np.allclose(JG.conj().T @ JG, np.eye(5)) and np.allclose(JG, JG.T))
    tab = [np.eye(5), JG, None, refl, None, None]
    for i in (2, 4, 5): tab[i] = np.array([[OM**jexp(i, y, h) for h in range(5)] for y in range(5)])/np.sqrt(5)
    check("the table of the six powers of J: matrix elements of J^0, ..., J^5; J^3 is the reflection and J^6 = 1",
          all(np.allclose(JP[i], tab[i]) for i in range(6)) and np.allclose(np.linalg.matrix_power(JG, 6), np.eye(5)))
    good = all(np.allclose(W(q, p) @ W(q2, p2), OM**(((p*q2 - q*p2)*HALF) % 5)*W((q + q2) % 5, (p + p2) % 5))
               for q, p, q2, p2 in itertools.product(range(5), repeat=4))
    check("W(q,p) W(q',p') = omega^{(pq'-qp')/2} W(q+q',p+p')", good)
    Y = rng.standard_normal((5, 5)) + 1j*rng.standard_normal((5, 5))
    tw = sum(W(q, p) @ Y @ W(q, p).conj().T for q in range(5) for p in range(5))/25
    check("the twirl over the 25 Weyl operators gives Tr(Y) 1/5; nontrivial Weyl operators are traceless with five simple eigenvalues",
          np.allclose(tw, np.trace(Y)*np.eye(5)/5) and all(abs(np.trace(W(q, p))) < 1e-12 and
          np.allclose(np.sort(np.angle(np.linalg.eigvals(W(q, p)))), np.sort(np.angle(OM**np.arange(5)))) for q in range(5) for p in range(5) if (q, p) != (0, 0)))
    good = all(np.allclose(GPH.conj() @ W(q, p) @ GPH, W(q, (p - q) % 5)) and np.allclose(F2 @ W(q, p) @ F2.conj().T, W((-p*HALF) % 5, (2*q) % 5))
               and np.allclose(JG @ W(q, p) @ JG.conj().T, W((3*q + 2*p) % 5, (4*q + 3*p) % 5)) for q in range(5) for p in range(5))
    check("phase gate^-1: W(q,p) -> W(q,p-q); Fourier: W(q,p) -> W(-p/2,2q); hence J W(q,p) J^dag = W(3q+2p, 4q+3p)", good)
    G1 = linear_map(lambda r, y: (r, y - r)); G2 = linear_map(lambda r, y: (r - y, y))
    check("U_0 is the product of two controlled subtractions, with the inverse (b,u) -> (b+u, b+2u); all U_i are unitary",
          np.allclose(G2 @ G1, U0) and np.allclose(U0.T, linear_map(lambda b, u: (b + u, b + 2*u))) and all(np.allclose(V.conj().T @ V, np.eye(25)) for V in U))
    good = all(np.allclose(U0 @ np.kron(W(q, p), W(q2, p2)) @ U0.T, np.kron(W((2*q - q2) % 5, (p + p2) % 5), W((q2 - q) % 5, (p + 2*p2) % 5)))
               for q, p, q2, p2 in itertools.product(range(5), repeat=4))
    check("U_0 (W(q,p) x W(q',p')) U_0^dag = W(2q-q',p+p') x W(q'-q,p+2p')", good)
    good = all(np.allclose(U[i] @ np.kron(W(q, p), np.eye(5)) @ U[i].conj().T, np.kron(W((2*q) % 5, p), W((-q) % 5, p))) for i in range(6) for q in range(5) for p in range(5))
    check("covariance (20): U_i (W(q,p) x 1) U_i^dag = W(2q,p) x W(-q,p) for all i", good)
    x00 = np.zeros(25, complex); x00[0] = 1
    check("for each flag the input U_i^dag |b,0> has a pure output", all(entropy(sigma(i, U[i].conj().T @ np.eye(25)[5*b])) < 1e-9 for i in range(6) for b in range(5)))

def part_B2(rng):
    print("B2. The code, the Kraus operators and the channel")
    # physical space C^6 x C^5 x C^5 with the index 25 i + 5 b + u
    L = np.zeros((150, 25), complex)
    for r in range(5):
        for h in range(5):
            for i in range(6):
                for y in range(5): L[25*i + 5*((2*r - y) % 5) + (y - r) % 5, 5*r + h] += JP[i][y, h]/np.sqrt(6)
    P = L @ L.conj().T
    check("the code (7): L is an isometry, P = L L^dag is a projection of rank 25 in dimension 150",
          np.allclose(L.conj().T @ L, np.eye(25)) and np.allclose(P @ P, P) and np.linalg.matrix_rank(P, tol=1e-9) == 25)
    check("L = 6^{-1/2} sum_i |i> x U_i, and L^dag (|i><i| x 1) L = 1/6: every codeword gives the same flag probabilities",
          np.allclose(L, np.vstack(U)/np.sqrt(6)) and all(np.allclose(L[25*i:25*i + 25].conj().T @ L[25*i:25*i + 25], np.eye(25)/6) for i in range(6)))
    Uc = np.zeros((150, 150), complex)
    for i in range(6): Uc[25*i:25*i + 25, 25*i:25*i + 25] = U[i]
    plus = np.kron(np.ones((6, 6))/6, np.eye(25))
    check("P = U (|+><+| x 1) U^dag for the controlled unitary U = sum_i |i><i| x U_i", np.allclose(Uc @ plus @ Uc.conj().T, P))
    errs = {}; kraus = {}
    for i in range(6):
        for u in range(5):
            E = np.zeros((30, 150))
            for b in range(5): E[5*i + b, 25*i + 5*b + u] = 1
            errs[(i, u)] = E
            M = np.zeros((5, 25), complex)
            for r in range(5):
                for h in range(5): M[(r - u) % 5, 5*r + h] = JP[i][(r + u) % 5, h]
            ket = np.zeros((6, 1)); ket[i] = 1; kraus[(i, u)] = np.kron(ket, M)/np.sqrt(6)
    check("the 30 operators E_{i,u} in (10) are Kraus operators: sum E^dag E = 1", np.allclose(sum(E.T @ E for E in errs.values()), np.eye(150)))
    check("K_{i,u} = E_{i,u} L is the formula (3) on the labeled levels, and sum K^dag K = 1", all(np.allclose(errs[k] @ L, kraus[k]) for k in errs)
          and np.allclose(sum(K.conj().T @ K for K in kraus.values()), np.eye(25)))
    rho = rand_state(rng)
    check("sum K rho K^dag = (1/6) sum_i |i><i| x Tr_E(U_i rho U_i^dag)  (12)", np.allclose(sum(K @ rho @ K.conj().T for K in kraus.values()), channel(rho)))
    # the channel Phi on five qubits (4): the operators K_{i,u} of (3) as 30 x 32 matrices; the labeled level |r,h> has the number 5r + h
    K3 = {}
    for i in range(6):
        for u in range(5):
            M = np.zeros((30, 32), complex)
            for r in range(5):
                for h in range(5): M[5*i + (r - u) % 5, 5*r + h] = JP[i][(r + u) % 5, h]/np.sqrt(6)
            K3[(i, u)] = M
    R = np.zeros((32, 32)); R[np.arange(7), np.arange(25, 32)] = 1                              # R = sum_{s=25}^{31} |s-25><s|
    Q = np.diag([1.0]*25 + [0.0]*7)                                                             # projection onto the labeled levels
    kphi = list(K3.values()) + [K @ R for K in K3.values()]
    check("the 60 Kraus operators K_{i,u} and K_{i,u} R of Phi: sum K^dag K = 1 on five qubits; R = Q R, R^dag R = 1 - Q, sum K_{i,u}^dag K_{i,u} = Q",
          len(kphi) == 60 and np.allclose(sum(K.conj().T @ K for K in kphi), np.eye(32)) and np.allclose(Q @ R, R)
          and np.allclose(R.T @ R, np.eye(32) - Q) and np.allclose(sum(K.conj().T @ K for K in K3.values()), Q))
    good = all(np.allclose(K3[k][:, :25], kraus[k]) and not K3[k][:, 25:].any() for k in K3)
    for (i, u), K in K3.items():
        KR = K @ R; expect = np.zeros((30, 32), complex)
        for j in range(7):
            r, h = divmod(j, 5); expect[5*i + (r - u) % 5, 25 + j] = JP[i][(r + u) % 5, h]/np.sqrt(6)
        good &= np.allclose(KR, expect)
    check("(3) vanishes on the seven levels without a label and equals E_{i,u} L on the labeled levels; K_{i,u} R has the entries <r+u|J^i|h>/sqrt6 at <25+5r+h|, 5r+h <= 6", good)
    big = rand_state(rng, 32); Eb = (Q @ big @ Q + R @ big @ R.T)[:25, :25]                    # E(rho) = Q rho Q + R rho R^dag
    emb = np.zeros((32, 32), complex); emb[:25, :25] = rho
    phi4 = sum(K @ (big + R @ big @ R.T) @ K.conj().T for K in K3.values())                    # the formula (4)
    check("Phi(rho) = sum K (rho + R rho R^dag) K^dag = N(E(rho)) with E(rho) = Q rho Q + R rho R^dag for a random five-qubit state; Phi = N on the labeled levels",
          np.allclose(phi4, sum(K @ big @ K.conj().T for K in kphi)) and np.allclose(phi4, channel(Eb)) and np.isclose(np.trace(Eb), 1)
          and np.allclose(sum(K @ emb @ K.conj().T for K in kphi), channel(rho)))
    return L, kraus

def part_B3(rng, L, kraus):
    print("B3. Proposition 1 for the example")
    x = rand_vec(rng); keys = sorted(kraus)
    vecs = np.array([kraus[k] @ x for k in keys]); G = vecs.conj() @ vecs.T
    spec = np.sort(np.linalg.eigvalsh(G))[::-1][:30]
    ref = np.sort(np.concatenate([np.linalg.eigvalsh(sigma(i, x))/6 for i in range(6)]))[::-1]
    check("the positive eigenvalues of G_x are those of the six matrices sigma_i(x)/6", np.allclose(spec, ref))
    w = np.linalg.eigvalsh(G); w = w[w > 1e-12]
    hval = lambda z: float(CONST) - sum(float(AK[k])*z**(k - 1) for k in AK)
    trf = sum(t*(np.log(6) + hval(6*t)) for t in w); meang = np.mean([gfun(sigma(i, x)) for i in range(6)])
    S = entropy(channel(np.outer(x, x.conj())))
    check("Tr f(G_x) = ln 6 + 3.075 - (1/6) sum_i g(sigma_i(x)) <= S(N(x x^dag)) for f(t) = t [ln 6 + h(6t)]",
          np.isclose(trf, np.log(6) + 3.075 - meang) and trf <= S + 1e-12 and np.isclose(S, np.log(6) + np.mean([entropy(sigma(i, x)) for i in range(6)])))
    R = {}
    for c in range(1, 5):
        V = np.zeros((25, 25), complex)                       # <t,k|V_c|r,h> = omega^{rk + cht}/5
        for r, h, t, k in itertools.product(range(5), repeat=4): V[5*t + k, 5*r + h] = OM**((r*k + c*h*t) % 5)/5
        assert np.allclose(V.conj().T @ V, np.eye(25))
        mats = np.array([(kraus[kb] @ V @ kraus[ka].T).reshape(-1) for ka in keys for kb in keys])
        R[c] = np.linalg.matrix_rank(mats, tol=1e-9)
    check("R(V_c) = dim span{K_beta V_c K_alpha^T}: 180 for c = +-2 and 900 for c = +-1", R == {1: 900, 2: 180, 3: 180, 4: 900}, str(R))
    rho = rand_state(rng); good = True; avg = np.zeros((30, 30), complex)
    for q in range(5):
        for p in range(5):
            Dg = np.kron(W(q, p), np.eye(5)); Yg = np.kron(np.eye(6), W((2*q) % 5, p)); out = channel(Dg @ rho @ Dg.conj().T)
            good &= np.allclose(out, Yg @ channel(rho) @ Yg.conj().T); avg += out/25
    check("the twirl (17): N(D_g rho D_g^dag) = Y_g N(rho) Y_g^dag with D_g = W(q,p) x 1, Y_g = 1 x W(2q,p), and the average is 1/30",
          good and np.allclose(avg, np.eye(30)/30))

def part_B4(rng, L):
    print("B4. Unitary errors, the code test and the Knill-Laflamme defect")
    P = L @ L.conj().T
    Z6 = np.diag(np.exp(2j*np.pi*np.arange(6)/6))
    errs = [np.kron(np.linalg.matrix_power(Z6, l), np.kron(np.eye(5), W(q, p))) for l in range(6) for q in range(5) for p in range(5)]
    rho = rand_state(rng)
    check("D(L rho L^dag) = N(rho) x 1_E/5 for the uniform mixture D of the 150 unitary errors (8)",
          np.allclose(sum(E @ (L @ rho @ L.conj().T) @ E.conj().T for E in errs)/150, np.kron(channel(rho), np.eye(5)/5)))
    X = rand_state(rng, 150); Eiu = []
    for i in range(6):
        for u in range(5):
            E0 = np.zeros((30, 150))
            for b in range(5): E0[5*i + b, 25*i + 5*b + u] = 1
            Eiu.append(E0)
    check("the identity (10): (1/150) sum T X T^dag = sum_{i,u} E_{i,u} X E_{i,u}^dag (x) 1_E/5 for a random operator X on H",
          np.allclose(sum(E @ X @ E.conj().T for E in errs)/150, np.kron(sum(E0 @ X @ E0.T for E0 in Eiu), np.eye(5)/5)))
    lhs = sum(E @ (P @ X @ P) @ E.conj().T for E in errs)/150 + np.trace((np.eye(150) - P) @ X)*np.eye(150)/150
    Rr = L.conj().T @ X @ L + np.trace((np.eye(150) - P) @ X)*np.eye(25)/25
    check("code test: D_P(X) = N(L^dag X L + Tr[(1-P)X] 1/25) x 1_E/5 for a random X, and N(1/25) = 1/30",
          np.allclose(lhs, np.kron(channel(Rr), np.eye(5)/5)) and np.allclose(channel(np.eye(25)/25), np.eye(30)/30))
    x = rand_vec(rng); vecs = np.array([E @ L @ x for E in errs]); G = vecs.conj() @ vecs.T; Gerr = G/150
    good = all(np.isclose(30**(j - 1)*np.trace(np.linalg.matrix_power(Gerr, j)).real, np.mean([np.trace(np.linalg.matrix_power(sigma(i, x), j)).real for i in range(6)]))
               for j in range(1, 6))
    check("Gram moments: 30^{j-1} Tr[(G^err)^j] = (1/6) sum_i Tr sigma_i^j for j = 1, ..., 5", good)
    off = (abs(G)**2).sum() - (abs(np.diag(G))**2).sum(); pbar = np.mean([np.trace(sigma(i, x) @ sigma(i, x)).real for i in range(6)])
    check("sum_{a != b} |<T_a L x, T_b L x>|^2 = 750 (mean purity) - 150 for a random codeword", np.isclose(off, 750*pbar - 150))
    x00 = np.zeros(25, complex); x00[0] = 1
    pur = [np.trace(sigma(i, x00) @ sigma(i, x00)).real for i in range(6)]
    check("|0,0>: pure for i = 0, 3 and maximally mixed otherwise; mean purity 7/15, hence C(P)^2 >= 200",
          np.allclose(pur, [1, .2, .2, 1, .2, .2]) and np.isclose(750*np.mean(pur) - 150, 200))
    check("the average output entropy of |0,0> is (2/3) ln 5", np.isclose(np.mean([entropy(sigma(i, x00)) for i in range(6)]), 2/3*np.log(5)))

def Psi(m, n, c=2):
    v = np.zeros((5, 5, 5, 5), complex)
    for r, h, t, k in itertools.product(range(5), repeat=4): v[r, h, t, k] = OM**((r*k + c*h*t + n*r - m*k) % 5)/25
    return v.reshape(625)
def rho_out(v, i, j):
    w = (np.kron(U[i], U[j]) @ v).reshape(5, 5, 5, 5); A = w.transpose(0, 2, 1, 3).reshape(25, 25); return A @ A.conj().T
def weyl_basis(v, w):
    """columns: eigenvectors of W(v,w); exponents: the eigenvalue of column k is omega^{expo[k]}"""
    if v == 0: return np.eye(5, dtype=complex), [(w*k) % 5 for k in range(5)]
    return np.linalg.matrix_power(GPH, (w*inv5(v)) % 5) @ FOUR, [(-v*k) % 5 for k in range(5)]

def part_B5(rng):
    print("B5. Two copies (floating point)")
    V2 = np.zeros((25, 25), complex)
    for r, h, t, k in itertools.product(range(5), repeat=4): V2[5*t + k, 5*r + h] = OM**((r*k + 2*h*t) % 5)/5
    omV = sum(np.kron(np.eye(25)[a], V2[:, a]) for a in range(25))/5
    check("Omega_2 = (1/5) sum_a |a> x V_2|a> for the unitary V_2, and it is maximally entangled between the two copies",
          np.allclose(omV, Psi(0, 0)) and np.allclose(V2.conj().T @ V2, np.eye(25)) and np.allclose(Psi(1, 3).reshape(25, 25) @ Psi(1, 3).reshape(25, 25).conj().T, np.eye(25)/25))
    good = True
    for (i, j, c) in [(1, 2, 2), (4, 5, 3), (0, 3, 1), (2, 2, 2), (5, 0, 4)]:
        w = (np.kron(U[i], U[j]) @ Psi(0, 0, c)).reshape(5, 5, 5, 5)
        for b, u, b2, u2 in itertools.product(range(5), repeat=4):
            e = (ALPHA[i]*((b + 2*u)**2 - c*c*(b2 + u2)**2*HALF) + c*BETA[i]*(b + 2*u)*(b2 + u2)
                 + ALPHA[j]*((b2 + 2*u2)**2 - (b + u)**2*HALF) + BETA[j]*(b2 + 2*u2)*(b + u)) % 5
            good &= abs(w[b, u, b2, u2] - EPS[i]*EPS[j]*OM**e/25) < 1e-12
    check("the amplitudes of (U_i x U_j) Omega_c: eps_i eps_j omega^{e(z,w)}/25 (five triples i, j, c)", good)
    good = good_meas = good_surv = True; chi = 0.0
    proj = lambda B, s: sum(OM**((-a*s) % 5)*np.linalg.matrix_power(B, a) for a in range(5))/5
    for i in range(6):
        for j in range(6):
            v, p, delta, eta = decoder_data(i, j)
            A1, A2 = W(delta[0], eta[0]), W(delta[1], eta[1]); A = np.kron(A1, A2)
            B1, x1 = weyl_basis(delta[0], eta[0]); B2, x2 = weyl_basis(delta[1], eta[1])
            good_meas &= all(np.allclose(A1 @ B1[:, k], OM**x1[k]*B1[:, k]) and np.allclose(A2 @ B2[:, k], OM**x2[k]*B2[:, k]) for k in range(5))
            states = []
            for m in range(5):
                for n in range(5):
                    rho = rho_out(Psi(m, n), i, j); states.append(rho); s = (p*m - v*n) % 5
                    good &= np.allclose(rho, proj(A, s)/5) and np.isclose(entropy(rho), np.log(5))
                    prob = np.array([[(np.kron(B1[:, k1], B2[:, k2]).conj() @ rho @ np.kron(B1[:, k1], B2[:, k2])).real for k2 in range(5)] for k1 in range(5)])
                    good_meas &= np.isclose(sum(prob[k1, k2] for k1 in range(5) for k2 in range(5) if (x1[k1] + x2[k2]) % 5 == s), 1)
            chi += (entropy(sum(states)/25) - np.mean([entropy(st) for st in states]))/36
            P1 = U[i].conj().T @ np.kron(A1, np.eye(5)) @ U[i]; P2 = U[j].conj().T @ np.kron(A2, np.eye(5)) @ U[j]
            good_surv &= np.allclose(P2, V2 @ P1.conj() @ V2.conj().T)
    check("rho = Pi_{pm-vn}(A)/5 with entropy ln 5 for all 900 combinations", good)
    check("separate measurements in the bases G^{w/v} F (or the computational basis): the exponents add up to pm - vn", good_meas)
    check("Holevo quantity of the 25 inputs: ln 5 nats per pair of copies", np.isclose(chi, np.log(5)), f"{chi/np.log(2):.6f} bits")
    check("surviving observables (30): A_2 = V_2 conj(A_1) V_2^dag for the pullbacks of the two Weyl operators (36 pairs)", good_surv)
    rho = rho_out(Psi(3, 1), 0, 0)
    prob = [[(np.kron(np.eye(5)[k], FOUR[:, l]).conj() @ rho @ np.kron(np.eye(5)[k], FOUR[:, l])).real for l in range(5)] for k in range(5)]
    check("i = j = 0: computational outcome k of B and Fourier outcome l of B' give 3k - l = m", np.isclose(sum(prob[k][l] for k in range(5) for l in range(5) if (3*k - l) % 5 == 3), 1))
    Z = np.diag([OM**k for k in range(5)]); Ebell = lambda c: np.array([[1.0 if u == (c*t) % 5 else 0.0 for u in range(5)] for t in range(5)])/np.sqrt(5)
    psi = np.einsum('kr,ht->rhtk', Ebell(1), Ebell(2)).astype(complex)
    psi = np.einsum('Rr,rhtk->Rhtk', FOUR, psi); psi = np.einsum('Tt,rhtk->rhTk', FOUR, psi)
    m, n = 2, 4
    psi = np.einsum('Rr,rhtk->Rhtk', np.linalg.matrix_power(Z, n), psi); psi = np.einsum('Kk,rhtk->rhtK', np.linalg.matrix_power(Z, (-m) % 5), psi)
    check("preparation from two Bell pairs: Psi_mn = Z_r^n Z_k^-m F_r F_t |phi_1>_{k,r} |phi_2>_{h,t}", np.allclose(psi.reshape(625), Psi(m, n)))
    std = np.zeros((5, 5, 5, 5), complex)
    for r in range(5):
        for h in range(5): std[r, h, r, h] = 1/5
    ents = np.array([[entropy(rho_out(std.reshape(625), i, j)) for j in range(6)] for i in range(6)])
    x00 = np.zeros(625, complex); x00[0] = 1
    check("ordinary maximally entangled input: average entropy (5/3) ln 5; product input |0,0>|0,0>: (4/3) ln 5",
          np.isclose(ents.mean(), 5/3*np.log(5)) and np.isclose(np.mean([[entropy(rho_out(x00, i, j)) for j in range(6)] for i in range(6)]), 4/3*np.log(5)))

def part_B6(rng):
    print("B6. Symmetry reduction")
    pts = [(r, h) for r in range(5) for h in range(5)]
    ms5 = list(itertools.combinations_with_replacement(range(25), 5))
    def tot(al): return (sum(pts[i][0] for i in al) % 5, sum(pts[i][1] for i in al) % 5)
    def shift(al, c): return tuple(sorted(5*((pts[i][0] + c[0]) % 5) + (pts[i][1] + c[1]) % 5 for i in al))
    cnt = Counter(tot(al) for al in ms5)
    check("dim Sym^5 = 118755; 4755 multisets with the sum 0 and 4750 for each other sum",
          len(ms5) == 118755 and cnt[(0, 0)] == 4755 and all(v == 4750 for a, v in cnt.items() if a != (0, 0)))
    orbits = defaultdict(list); seen = set()
    for al in ms5:
        if al in seen: continue
        seen |= set(shift(al, c) for c in pts); orbits[tot(al)].append((al, [c for c in pts if shift(al, c) == al]))
    dims = Counter(sum(1 for al, st in orbits[a] if all((b[0]*c[0] + b[1]*c[1]) % 5 == 0 for c in st)) for a in pts for b in pts)
    check("one sector of dimension 195 and 624 sectors of dimension 190; stabilizers have 1 or 5 elements",
          dims == Counter({190: 624, 195: 1}) and set(len(st) for a in pts for al, st in orbits[a]) == {1, 5})
    ms4 = list(itertools.combinations_with_replacement(range(25), 4)); cent = [al for al in ms4 if tot(al) == (0, 0)]
    check("819 multisets of four sites with mean zero", len(ms4) == 20475 and len(cent) == 819)
    cidx = {al: k for k, al in enumerate(cent)}
    def iota(a, b):
        basis = [(al, st) for al, st in orbits[a] if all((b[0]*c[0] + b[1]*c[1]) % 5 == 0 for c in st)]
        Pm = np.zeros((819, len(basis)), complex)
        for col, (al, st) in enumerate(basis):
            for j, nj in Counter(al).items():
                rest = list(al); rest.remove(j)
                beta = shift(tuple(rest), ((a[0] - pts[j][0]) % 5, (a[1] - pts[j][1]) % 5))
                Pm[cidx[beta], col] += OM**((-(b[0]*pts[j][0] + b[1]*pts[j][1])) % 5)*np.sqrt(nj/(5*len(st)))
        return Pm, basis
    good = True
    for a, b in [((0, 0), (0, 0)), ((1, 0), (0, 2)), ((2, 3), (4, 1)), ((0, 0), (1, 2))]:
        Pm, basis = iota(a, b); good &= np.allclose(Pm.conj().T @ Pm, np.eye(Pm.shape[1]))
    check("Lemma (inclusion): P_nu is an isometry (four sectors)", good)
    a, b = (1, 0), (0, 2); Pm, basis = iota(a, b); good = True
    for col in (0, 7, 100, 189):
        al, st = basis[col]; vec = defaultdict(complex); exp = defaultdict(complex)
        for c in pts:
            ph = OM**((b[0]*c[0] + b[1]*c[1]) % 5)/(5*np.sqrt(len(st))); al2 = shift(al, c)
            for j, nj in Counter(al2).items():
                rest = list(al2); rest.remove(j); vec[(j, tuple(rest))] += ph*np.sqrt(nj/5)
        for r in range(25):
            mean = ((pts[r][0] - a[0]) % 5, (pts[r][1] - a[1]) % 5)
            for bi in np.nonzero(Pm[:, col])[0]:
                exp[(r, shift(cent[bi], mean))] += OM**((b[0]*pts[r][0] + b[1]*pts[r][1]) % 5)/5*Pm[bi, col]
        good &= all(abs(vec[k] - exp[k]) < 1e-12 for k in set(vec) | set(exp))
    check("Lemma (inclusion): iota Z_nu = Omega_nu (x) P_nu (direct expansion of four basis vectors)", good)
    def Lnu(a, b):
        M = np.zeros((25, 25), complex)
        for d in range(25):
            dd = 5*((2*a[0] - pts[d][0]) % 5) + (2*a[1] - pts[d][1]) % 5
            M[dd, d] = OM**((b[0]*(pts[d][0] - a[0]) + b[1]*(pts[d][1] - a[1])) % 5)/5
        return M
    labs = [((0, 0), (0, 0)), ((0, 0), (1, 3)), ((2, 1), (0, 0)), ((2, 1), (1, 3))]
    check("L_nu is Hermitian with Frobenius norm one", all(np.allclose(Lnu(*x), Lnu(*x).conj().T) and np.isclose(np.linalg.norm(Lnu(*x)), 1) for x in labs))
    a, b = (2, 1), (1, 3); Om = np.zeros((25, 25), complex)
    for r in range(25): Om[r, 5*((pts[r][0] - a[0]) % 5) + (pts[r][1] - a[1]) % 5] = OM**((b[0]*pts[r][0] + b[1]*pts[r][1]) % 5)/5
    PT = np.einsum('rc,sd->scrd', Om, Om.conj()).reshape(625, 625)          # <s,c|(Omega Omega^dag)^{T_1}|r,d> = Omega[r,c] conj(Omega[s,d])
    def coord(x1, c):                                                         # (first site, mean) -> index of (mu, d)
        mu = (HALF*(pts[x1][0] + pts[c][0]) % 5, HALF*(pts[x1][1] + pts[c][1]) % 5); d = ((pts[x1][0] - pts[c][0]) % 5, (pts[x1][1] - pts[c][1]) % 5)
        return 25*(5*mu[0] + mu[1]) + 5*d[0] + d[1]
    perm = np.array([coord(x1, c) for x1 in range(25) for c in range(25)]); Vp = np.zeros((625, 625)); Vp[perm, np.arange(625)] = 1
    check("Lemma (blocks): the partial transpose of the projection onto Omega_nu is (1/5) 1 (x) L_nu", np.allclose(Vp @ PT @ Vp.T, np.kron(np.eye(25), Lnu(a, b))/5))
    # blocks of the dual term between different sectors: the partial trace over mu of (|Omega_nu><Omega_nu'|)^{T_1} vanishes
    def Omat(a, b):
        M = np.zeros((25, 25), complex)
        for r in range(25): M[r, 5*((pts[r][0] - a[0]) % 5) + (pts[r][1] - a[1]) % 5] = OM**((b[0]*pts[r][0] + b[1]*pts[r][1]) % 5)/5
        return M
    Om = Omat(a, b); worst = 0.0; same = None; inv = np.argsort(perm)
    for a2 in pts:
        for b2 in pts:
            PT2 = np.einsum('rc,sd->scrd', Om, Omat(a2, b2).conj()).reshape(625, 625)
            red = np.einsum('mdme->de', PT2[np.ix_(inv, inv)].reshape(25, 25, 25, 25))
            if (a2, b2) == (a, b): same = red
            else: worst = max(worst, np.abs(red).max())
    check("Lemma 9: the partial trace over mu of (|Omega_nu><Omega_nu'|)^{T_1} is 5 L_nu for nu' = nu and zero for the 624 other sectors",
          np.allclose(same, 5*Lnu(a, b)) and worst < 1e-12, f"largest entry for nu' != nu: {worst:.1e}")
    # the displacements on the cut: conj(D) (x) D^{(x)4} = T (x) 1 (x) 1 with T|mu> = omega^{-2 p.mu - p.q}|mu+q>   (exact, integers mod 5)
    def cut_coordinates(x1, th):
        c = ((-sum(pts[z][0] for z in th)) % 5, (-sum(pts[z][1] for z in th)) % 5)                 # the mean: 1/4 = -1
        mu = ((HALF*(pts[x1][0] + c[0])) % 5, (HALF*(pts[x1][1] + c[1])) % 5); d = ((pts[x1][0] - c[0]) % 5, (pts[x1][1] - c[1]) % 5)
        return mu, d, shift(th, ((-c[0]) % 5, (-c[1]) % 5))
    good = True
    samples = [(int(rng.integers(25)), tuple(sorted(int(z) for z in rng.integers(25, size=4)))) for _ in range(12)]
    for q in pts:
        for pp in pts:
            for x1, th in samples:
                mu, d, w = cut_coordinates(x1, th)
                e = -(pp[0]*(pts[x1][0] + HALF*q[0]) + pp[1]*(pts[x1][1] + HALF*q[1]))             # conj(D) on the first tensor factor
                e += sum(pp[0]*(pts[z][0] + HALF*q[0]) + pp[1]*(pts[z][1] + HALF*q[1]) for z in th)  # D on the other four tensor factors
                x1n = 5*((pts[x1][0] + q[0]) % 5) + (pts[x1][1] + q[1]) % 5
                mu2, d2, w2 = cut_coordinates(x1n, shift(th, q))
                good &= (mu2 == ((mu[0] + q[0]) % 5, (mu[1] + q[1]) % 5) and d2 == d and w2 == w
                         and (e - (-2*(pp[0]*mu[0] + pp[1]*mu[1]) - (pp[0]*q[0] + pp[1]*q[1]))) % 5 == 0)
    check("Lemma 9: conj(D_gamma) (x) D_gamma^{(x)4} shifts mu by q with the phase omega^{-2p.mu - p.q} and fixes d and the centered multiset (625 displacements, 12 basis vectors)", good)
    S = np.array([[3, 2], [4, 3]])
    check("the matrix of J on Weyl labels has determinant one and order six", round(np.linalg.det(S)) % 5 == 1 and
          (np.linalg.matrix_power(S, 6) % 5 == np.eye(2)).all() and (np.linalg.matrix_power(S, 3) % 5 == 4*np.eye(2)).all())

# ----------------------------------------------------------------------------- B7: the SDP relaxation (Proposition 2)
def sym_projector(k, n):
    """the projection onto Sym^n(C^k) as a matrix on (C^k)^{(x)n}"""
    dim = k**n; P = np.zeros((dim, dim)); idx = np.arange(dim).reshape((k,)*n)
    for perm in itertools.permutations(range(n)): P[idx.transpose(perm).reshape(-1), np.arange(dim)] += 1
    return P/factorial(n)
def dicke_projector(n):
    """the projection onto Sym^n(C^2): equal weights on the bit strings of each Hamming weight"""
    wt = np.array([bin(i).count("1") for i in range(2**n)]); P = (wt[:, None] == wt[None, :]).astype(float)
    return P/np.array([comb(n, w) for w in wt])[None, :]
def ptranspose_first(A, k):
    K = A.shape[0]//k; return A.reshape(k, K, k, K).transpose(2, 1, 0, 3).reshape(k*K, k*K)

def part_B7(rng):
    print("B7. The SDP relaxation (Proposition 2) on small examples")
    # (a) the operator F of a random code: k = 3, four Kraus operators C^3 -> C^3, f of degree r = 3
    k, D, m, r = 3, 3, 4, 3
    A = np.linalg.qr(rng.standard_normal((D*m, k)) + 1j*rng.standard_normal((D*m, k)))[0].reshape(m, D, k)   # K_alpha = A[alpha]
    B = [[A[al].conj().T @ A[be] for be in range(m)] for al in range(m)]                                     # compressed error products
    bco = [0.7, -1.3, 0.9]; P3 = sym_projector(k, r); Fop = np.zeros((k**r, k**r), complex)
    for j in range(1, r + 1):
        Cj = np.zeros((k**r, k**r), complex)
        for als in itertools.product(range(m), repeat=j):
            T = np.eye(1)
            for s in range(j): T = np.kron(T, B[als[s]][als[(s + 1) % j]])
            Cj += np.kron(T, np.eye(k**(r - j)))
        Cj = P3 @ Cj @ P3; Fop += bco[j - 1]*(Cj + Cj.conj().T)/2
    good = True
    for _ in range(5):
        x = rand_vec(rng, k); G = np.array([[np.vdot(A[al] @ x, A[be] @ x) for be in range(m)] for al in range(m)])
        xr = x
        for _ in range(r - 1): xr = np.kron(xr, x)
        good &= abs(np.vdot(xr, Fop @ xr) - sum(bco[j - 1]*np.trace(np.linalg.matrix_power(G, j)) for j in range(1, r + 1))) < 1e-10
    check("<x^r|F|x^r> = Tr f(G_x) with F = sum_j b_j C_j for a random code (k = 3, four Kraus operators, r = 3)", good)
    # (b) Slater's condition: Gamma_n(Pi_n) is positive definite on C^k (x) Sym^{n-1}(C^k)
    good = True; smallest = []
    for (kk, n) in ((2, 3), (3, 3), (2, 5)):
        Q = np.kron(np.eye(kk), sym_projector(kk, n - 1)); G = ptranspose_first(sym_projector(kk, n), kk)
        w = np.linalg.eigvalsh(Q @ G @ Q); rk = int(round(np.trace(Q))); smallest.append(w[-rk])
        good &= np.allclose(Q @ G @ Q, G) and w[-rk] > 1e-6 and abs(w[:-rk]).max() < 1e-12
    check("Slater's condition: the partial transpose of the projection onto Sym^n is positive definite on C^k (x) Sym^{n-1}  [(k,n) = (2,3), (3,3), (2,5)]",
          good, "smallest eigenvalues " + ", ".join(f"{v:.4f}" for v in smallest))
    # (c) symmetry: Gamma_n(D^n X D^n*) = (conj(D) x D^{n-1}) Gamma_n(X) (conj(D) x D^{n-1})*, and the dual identity
    kk, n = 3, 3; Pn = sym_projector(kk, n); Z = rng.standard_normal((27, 27)) + 1j*rng.standard_normal((27, 27)); X = Pn @ Z @ Z.conj().T @ Pn; X /= np.trace(X)
    Dg = np.linalg.qr(rng.standard_normal((3, 3)) + 1j*rng.standard_normal((3, 3)))[0]; Dn = np.kron(np.kron(Dg, Dg), Dg); V = np.kron(Dg.conj(), np.kron(Dg, Dg))
    Z2 = rng.standard_normal((27, 27)) + 1j*rng.standard_normal((27, 27)); Yv = Z2 @ Z2.conj().T
    gstar = lambda Yop: Pn @ ptranspose_first(Yop, kk) @ Pn
    check("symmetry: Gamma_n(D^n X D^n*) = V Gamma_n(X) V* and Gamma_n^*(V* Y V) = D^n* Gamma_n^*(Y) D^n with V = conj(D) (x) D^{n-1}; Tr[Y Gamma_n(X)] = Tr[Gamma_n^*(Y) X]",
          np.allclose(ptranspose_first(Dn @ X @ Dn.conj().T, kk), V @ ptranspose_first(X, kk) @ V.conj().T)
          and np.allclose(gstar(V.conj().T @ Yv @ V), Dn.conj().T @ gstar(Yv) @ Dn) and np.isclose(np.trace(Yv @ ptranspose_first(X, kk)), np.trace(gstar(Yv) @ X)))
    # (d) the de Finetti estimate: k = 2, r = 2, n = 8;  tau' = w_{n-r} int |phi^r><phi^r| <phi^n|X|phi^n> dphi = (w_{n-r}/w_{n+r}) Tr_n[Pi_{n+r} (1 (x) X)]
    check("the projection onto Sym^n(C^2) by Hamming weights agrees with the average over permutations (n = 5)", np.allclose(dicke_projector(5), sym_projector(2, 5)))
    kk, r, n = 2, 2, 8; wn = lambda j: comb(j + kk - 1, kk - 1); delta = wn(n - r)/wn(n); Pn = dicke_projector(n); Pnr = dicke_projector(n + r)
    states = []
    Z = rng.standard_normal((2**n, 2**n)) + 1j*rng.standard_normal((2**n, 2**n)); X = Pn @ Z @ Z.conj().T @ Pn; states.append(("a random state", X/np.trace(X)))
    v = (np.array([bin(i).count("1") for i in range(2**n)]) == n//2).astype(float); v /= np.linalg.norm(v); states.append(("the Dicke state of weight 4", np.outer(v, v)))
    v = rng.standard_normal(2**n) + 1j*rng.standard_normal(2**n); v = Pn @ v; v /= np.linalg.norm(v); states.append(("a random pure state", np.outer(v, v.conj())))
    good = True; dists = []
    for name, X in states:
        xi = np.einsum('aebe->ab', X.reshape(2**r, 2**(n - r), 2**r, 2**(n - r)))
        taup = wn(n - r)/wn(n + r)*np.einsum('aebe->ab', (Pnr @ np.kron(np.eye(2**r), X)).reshape(2**r, 2**n, 2**r, 2**n))
        alpha = (1 - 2*delta)*xi + taup; dist = np.abs(np.linalg.eigvalsh(taup/delta - xi)).sum(); dists.append(dist)
        good &= (abs(np.trace(taup) - delta) < 1e-10 and abs(np.trace(alpha) - (1 - delta)) < 1e-10 and np.linalg.eigvalsh((alpha + alpha.conj().T)/2)[0] > -1e-10
                 and np.linalg.eigvalsh((taup + taup.conj().T)/2)[0] > -1e-10 and dist <= 2*(1 - delta)/delta + 1e-10)
    check(f"de Finetti estimate (k = 2, r = 2, n = 8, delta = {delta:.4f}): Tr tau' = delta, alpha = (1-2 delta) xi + tau' >= 0, Tr alpha = 1 - delta, ||tau - xi||_1 <= 2(1-delta)/delta = {2*(1 - delta)/delta:.4f}",
          good, "trace distances " + ", ".join(f"{d:.4f}" for d in dists))
    check("delta = prod_i (1 - r/(n+i)) >= 1 - (k-1) r/(n+1) for all k <= 30, r <= 6, r <= n <= 60",
          all(abs(Fr(comb(n - r + k - 1, k - 1), comb(n + k - 1, k - 1)) - prod(Fr(n + i - r, n + i) for i in range(1, k))) == 0
              and Fr(comb(n - r + k - 1, k - 1), comb(n + k - 1, k - 1)) >= 1 - Fr((k - 1)*r, n + 1)
              for k in range(2, 31) for r in range(1, 7) for n in range(r, 61)))

# ============================================================================= Part C: local optimization
def unit(v):
    x = v[:25] + 1j*v[25:]; return x/np.linalg.norm(x)
def mean_entropy(v):
    x = unit(v); return float(np.mean([entropy(sigma(i, x)) for i in range(6)]))
def mean_g(v):
    x = unit(v); return float(np.mean([gfun(sigma(i, x)) for i in range(6)]))
def mean_purity(v):
    x = unit(v); return float(np.mean([np.trace(sigma(i, x) @ sigma(i, x)).real for i in range(6)]))
def multistart(fun, sign, rng, nstart):
    best = np.inf
    for _ in range(nstart):
        res = minimize(lambda v: sign*fun(v), rng.standard_normal(50), method="L-BFGS-B", options={"maxiter": 3000})
        best = min(best, res.fun)
    return sign*best

def part_C(rng, nstart):
    print(f"C. Local optimization from {nstart} random starting points each (floating point; not a proof)")
    s1 = multistart(mean_entropy, 1, rng, nstart)
    print(f"  C1 smallest average output entropy found: {s1:.7f}   [(1/2) ln 5 = {np.log(5)/2:.7f}, proved bound 0.805289]")
    print(f"     this would give chi_max = {(np.log(5) - s1)/np.log(2):.4f} bits and a gain of {(s1 - np.log(5)/2)/np.log(2):.4f} bits per channel use")
    g1 = multistart(mean_g, -1, rng, nstart)
    print(f"  C2 largest flag average of g found: {g1:.7f}   [SDP bound of Lemma 1: 2.269711, threshold {3.075 - np.log(5)/2:.6f}]")
    print(f"     hence the value of the SDP of Lemma 1 lies between {g1:.7f} and 2.269711: the relaxation loses at most {2.269711 - g1:.1e}")
    p1 = multistart(mean_purity, -1, rng, nstart)
    print(f"  C3 largest mean purity found: {p1:.7f}   [C(P)^2 = 750 x this - 150 = {750*p1 - 150:.2f}; |0,0> gives 7/15 = {7/15:.7f}]")
    check("C1 is larger than (1/2) ln 5, C2 is below the proved bound, C3 is at least 7/15", s1 > np.log(5)/2 and g1 < 2.269711 and p1 >= 7/15 - 1e-9)

if __name__ == "__main__":
    t0 = time.time(); rng = np.random.default_rng(2026)
    nstart = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    part_A1(); part_A2(); part_A3(); part_A4(); part_A5()
    part_B1(rng); L, kraus = part_B2(rng); part_B3(rng, L, kraus); part_B4(rng, L); part_B5(rng); part_B6(rng); part_B7(rng)
    part_C(rng, nstart)
    print(f"\n{'ALL CHECKS PASSED' if ok_all else 'SOME CHECKS FAILED'}   ({time.time()-t0:.0f}s)")
    sys.exit(0 if ok_all else 1)
