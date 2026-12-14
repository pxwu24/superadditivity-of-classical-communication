#!/usr/bin/env python3
"""
five_qubit_sdp_check.py -- independent floating point solution of the dual semidefinite program behind the SDP
bound (Lemma 1) of the Letter "Low dimensional constructions to superadditivity of classical communication over quantum channels".

Lemma 1 states that the semidefinite program (SDP)

        maximize Tr(M X)   subject to   X >= 0 on Sym^5 V,   Tr X = 1,   Gamma(X) >= 0

has a value of at most 2.269711.  Here V = C^5 (x) C^5, M is the moment operator on Sym^5 V (dimension 118755)
and Gamma is the partial transposition of the first tensor factor.  In particular  (1/6) sum_i g(sigma_i(x)) <= 2.269711
for every unit vector x, where g(sigma) = 10.3384 Tr sigma^2 - 18.289 Tr sigma^3 + 17.5592 Tr sigma^4
- 6.5336 Tr sigma^5.  The proof is a feasible point of the dual SDP: an operator Y >= 0 on V (x) Sym^4 V with
M + Gamma^*(Y) <= 2.269711.  By the symmetry under the Weyl displacements one can take Y = 1 (x) C/5, and the
operator inequality splits into 625 sectors (the reduced dual SDP of the Supplemental Material).  The programs in
"verification" generate dyadic factors and check them with explicit rounding bounds. The repository
does not include precomputed factors. This independent floating-point calculation

  1. builds the blocks M_nu of the moment operator on the 625 sectors from the gates;
  2. solves the reduced dual SDP approximately: it searches for a matrix C >= 0 with the relaxed reflection
     iteration described in the Supplemental Material (25 representative sectors, rotation invariant ansatz),
     260 iterations with target 2.269694 by default;
  3. tests the result on ALL 625 sectors, without using the rotation symmetry: it computes the largest
     eigenvalue of M_nu + Xi_nu(C) for every sector nu, where Y = 1 (x) C/5.  This number is an upper bound for
     the value of the SDP.  The largest eigenvalue of M alone is the value without the constraint Gamma(X) >= 0;
  4. tests the whole construction on a random product vector x:  sum_nu <xi_nu|M_nu|xi_nu> must be the flag
     average of g, and sum_nu <xi_nu|Xi_nu(C)|xi_nu> must be Tr[Y Gamma((xx^dag)^{(x)5})], which is computed
     directly on V (x) Sym^4 V.  The second identity uses only the diagonal blocks of Gamma^*(Y), so it also
     tests that Gamma^*(Y) has no blocks between different sectors.

Everything is IEEE double precision arithmetic without error bounds: this is a numerical reproduction and not a
proof.  The bound is useful if it is below the threshold 3.075 - (1/2) ln 5 = 2.270281.

Labels.  The six gates of the Letter are the powers J^i, i = 0, ..., 5, of the gate J with the entries
omega^{2(y^2+yh+h^2)}/sqrt(5).  Internally this program labels them by the six elements t = gamma^i of norm one of
the field F_25 = F_5[theta], theta^2 = 2, where gamma = -2 - 2 theta, so that Q_t Q_t' = Q_{tt'}.  This labeling
makes the rotation symmetry of the six splittings explicit, which is used only in the search (step 2).  The
program checks at the start that the gates Q_t are the powers of J.

Run:   python3 five_qubit_sdp_check.py                    (numpy only; about one hour and 2 GB of memory)
       python3 five_qubit_sdp_check.py --save c.npz       (store the matrix C and the bases, also every 20 iterations)
       python3 five_qubit_sdp_check.py --load c.npz       (only the steps 3 and 4, about 6 minutes)
       python3 five_qubit_sdp_check.py --init c.npz --iterations 100 --save c2.npz
                                                          (continue the search from a stored matrix C)
"""
import argparse, itertools, sys, time
from math import comb, factorial
import numpy as np

# ============================================================================= arithmetic and gates
ZETA = np.exp(2j*np.pi/5)
Z5 = np.array([ZETA**k for k in range(5)])
INV = {1: 1, 2: 3, 3: 2, 4: 4}
HALF = 3
def knorm(x): return (x[0]*x[0] - 2*x[1]*x[1]) % 5
def kmul(x, y): return ((x[0]*y[0] + 2*x[1]*y[1]) % 5, (x[0]*y[1] + x[1]*y[0]) % 5)
def kconj(x): return (x[0] % 5, (-x[1]) % 5)
T = [(a, b) for a in range(5) for b in range(5) if knorm((a, b)) == 1]              # the six flags
def Qgate(t):
    a, b = t; M = np.zeros((5, 5), complex)
    for j in range(5):
        for h in range(5):
            if b == 0: M[j, h] = 1.0 if j == (a*h) % 5 else 0.0
            else: M[j, h] = ZETA**(((2*j*h - a*(j*j + h*h))*INV[(2*b) % 5]) % 5)/np.sqrt(5)
    return M
PERM = np.zeros((25, 25))
for _r in range(5):
    for _j in range(5): PERM[5*((2*_r - _j) % 5) + ((_j - _r) % 5), 5*_r + _j] = 1.0
UT = {t: PERM @ np.kron(np.eye(5), Qgate(t)) for t in T}
# the gates Q_t are the six powers of the gate J of the Letter: Q_{gamma^i} = J^i for gamma = -2 - 2 theta
_J = np.array([[ZETA**((2*(y*y + y*h + h*h)) % 5) for h in range(5)] for y in range(5)])/np.sqrt(5); _g = (1, 0)
for _i in range(6):
    assert _g in T and np.allclose(Qgate(_g), np.linalg.matrix_power(_J, _i)); _g = kmul(_g, (3, 3))
assert _g == (1, 0)
KAPPA = np.array([10.3384, -18.289, 17.5592, 0.0, -6.5336, 0.0])    # coefficients of g for the cycle types (12), (123), (1234), (12)(34), (12345), (123)(45)
CONST = 3.075                                                         # S(sigma) >= CONST - g(sigma)
BOUND = 2.269711                                                      # the SDP bound of Lemma 1
def G_of_spectrum(lam):
    mu = [None, None] + [(lam**j).sum() for j in range(2, 6)]
    return KAPPA[0]*mu[2] + KAPPA[1]*mu[3] + KAPPA[2]*mu[4] + KAPPA[3]*mu[2]**2 + KAPPA[4]*mu[5] + KAPPA[5]*mu[2]*mu[3]
def mean_G(x):
    out = 0.0
    for t in T:
        A = (UT[t] @ x).reshape(5, 5); out += G_of_spectrum(np.linalg.eigvalsh(A @ A.conj().T))/6
    return out

# ============================================================================= multisets of five positions, sectors
PTS = np.array([(r, h) for r in range(5) for h in range(5)])                         # position code x = 5 r + h
BIN = np.array([[comb(n, k) for k in range(6)] for n in range(30)], dtype=np.int64)
def rank(rows):
    """index of a multiset of five position codes (any order)"""
    s = np.sort(rows, axis=-1); out = np.zeros(s.shape[:-1], dtype=np.int64)
    for k in range(5): out += BIN[s[..., k] + k, k + 1]
    return out
MS = np.array(list(itertools.combinations_with_replacement(range(25), 5)), dtype=np.int64)
MS = MS[np.argsort(rank(MS))]; assert (rank(MS) == np.arange(len(MS))).all()
NMS = len(MS); assert NMS == 118755
def _orderings(ms, total):
    out = np.full(len(ms), float(total))
    for i in range(len(ms)):
        for c in np.unique(ms[i], return_counts=True)[1]: out[i] /= factorial(int(c))
    return out
NORD = _orderings(MS, 120)                                                           # number of orderings of a multiset
TOT = (PTS[MS][:, :, 0].sum(axis=1) % 5)*5 + (PTS[MS][:, :, 1].sum(axis=1) % 5)      # total position (as a code)
def shift_codes(codes, c): return ((codes//5 + c[0]) % 5)*5 + (codes % 5 + c[1]) % 5
def dot(c1, c2): return ((c1//5)*(c2//5) + (c1 % 5)*(c2 % 5)) % 5
# orbits of the common translations
ORB = -np.ones(NMS, dtype=np.int64); SHIFT = np.zeros(NMS, dtype=np.int64); _reps = []; STAB = []
for _i in range(NMS):
    if ORB[_i] >= 0: continue
    _cs = []
    for _c in range(25):
        _j = int(rank(shift_codes(MS[_i], PTS[_c])))
        if ORB[_j] < 0: ORB[_j] = len(_reps); SHIFT[_j] = _c
        if _j == _i: _cs.append(_c)
    _reps.append(_i); STAB.append(_cs)
REPS = np.array(_reps); HST = np.array([len(s) for s in STAB], dtype=float); NORB = len(REPS); ORB_TOT = TOT[REPS]

_sector_cache = {}
def sector(a, b):
    """orbits which span the sector (a,b): total position a, frequency b (both as codes)"""
    if (a, b) not in _sector_cache:
        ids = np.array([o for o in np.nonzero(ORB_TOT == a)[0] if all(dot(b, c) == 0 for c in STAB[o])])
        loc = -np.ones(NORB, dtype=np.int64); loc[ids] = np.arange(len(ids)); _sector_cache[(a, b)] = (ids, loc)
    return _sector_cache[(a, b)]
def project(rows_ms, cols, amps, a, b, ncols, hcol):
    """matrix in the basis |alpha;b> of the sector (a,b) from entries (multiset, column, amplitude)"""
    ids, loc = sector(a, b)
    keep = TOT[rows_ms] == a; rows_ms, cols, amps = rows_ms[keep], cols[keep], amps[keep]
    o = ORB[rows_ms]; l = loc[o]; keep = l >= 0
    o, l, cols, amps, rows_ms = o[keep], l[keep], cols[keep], amps[keep], rows_ms[keep]
    w = amps*np.sqrt(HST[o]/hcol[cols])*Z5[(-dot(b, SHIFT[rows_ms])) % 5]; flat = l*ncols + cols; size = len(ids)*ncols
    return (np.bincount(flat, weights=w.real, minlength=size) + 1j*np.bincount(flat, weights=w.imag, minlength=size)).reshape(len(ids), ncols)
def sector_components(x, a, b):
    """components of x^{(x)5} in the basis of the sector (a,b)"""
    ids, loc = sector(a, b); rows = np.nonzero(TOT == a)[0]
    amps = np.sqrt(NORD[rows])*x[MS[rows]].prod(axis=1); o = ORB[rows]; l = loc[o]; keep = l >= 0
    w = amps[keep]*np.sqrt(HST[o[keep]])/5*Z5[(-dot(b, SHIFT[rows[keep]])) % 5]
    return np.bincount(l[keep], weights=w.real, minlength=len(ids)) + 1j*np.bincount(l[keep], weights=w.imag, minlength=len(ids))

# ============================================================================= the moment operator
PERMS5 = np.array(list(itertools.permutations(range(5))))
CYCLES = [np.array(p) for p in ([1, 0, 2, 3, 4], [1, 2, 0, 3, 4], [1, 2, 3, 0, 4], [1, 0, 3, 2, 4], [1, 2, 3, 4, 0], [1, 2, 0, 4, 3])]
JJ = np.array(list(itertools.product(range(5), repeat=5)))
def _out_tables(t):
    Qt = Qgate(t); pos = np.zeros((25, 5), dtype=np.int64); amp = np.zeros((25, 5), complex)
    for x in range(25):
        r, h = divmod(x, 5)
        for j in range(5): pos[x, j] = 5*((2*r - j) % 5) + (j - r) % 5; amp[x, j] = Qt[j, h]
    return pos, amp
OUT = {t: _out_tables(t) for t in T}
def _label_map(t):
    """sector label of the input picture -> sector label of the picture (B,E) after U_t^{(x)5} (covariance, Lemma 3)"""
    gens = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]; rows = []         # (q,p,v,l)
    for (q, p, v, l) in gens:
        u = (q, p); z = (v, (l*HALF) % 5); tz = kmul(kconj(t), z)
        u2 = ((tz[0] - u[0]) % 5, (tz[1] - u[1]) % 5); u1 = ((2*u[0] - tz[0]) % 5, (2*u[1] - tz[1]) % 5)
        rows.append((u1[0], (u1[1]*HALF) % 5, u2[0], (-u2[1]) % 5))                   # W_B = W(q1,p1/2), W_E = W(q2,-p2)
    A = np.zeros((4, 4), dtype=np.int64)
    for col, (ar, ah, br, bh) in enumerate(np.eye(4, dtype=np.int64)):
        target = [(p*ar - q*br + l*ah - v*bh) % 5 for (q, p, v, l) in gens]
        sol = [c for c in itertools.product(range(5), repeat=4)
               if all((pB*c[0] - qB*c[2] + pE*c[1] - qE*c[3]) % 5 == tg for (qB, pB, qE, pE), tg in zip(rows, target))]
        assert len(sol) == 1; A[:, col] = sol[0]
    return A
LABEL = {t: _label_map(t) for t in T}
def out_label(t, a, b):
    w = LABEL[t].dot(np.array([a//5, a % 5, b//5, b % 5])) % 5; return int(5*w[0] + w[1]), int(5*w[2] + w[3])
def change_of_basis(t, a, b):
    """U_t^{(x)5} from the sector (a,b) of the input picture to a sector of the picture (B,E)"""
    ids, _ = sector(a, b); n = len(ids); a2, b2 = out_label(t, a, b); pos, amp = OUT[t]
    s0 = MS[REPS[ids]]; P = pos[s0[:, None, :], JJ[None, :, :]]; Am = amp[s0[:, None, :], JJ[None, :, :]].prod(axis=2)
    rk = rank(P); w = Am*np.sqrt(NORD[REPS[ids]][:, None]/NORD[rk]); cols = np.repeat(np.arange(n), 3125); nz = np.abs(w.ravel()) > 0
    return project(rk.ravel()[nz], cols[nz], w.ravel()[nz], a2, b2, n, HST[ids]), (a2, b2)
_perm_cache = {}
def permutation_block(a, b):
    """compression of the six permutations of the retained systems, with the coefficients of G, to a sector of the picture (B,E).
    The average over all 120 orderings of the source string is necessary: the permutations do not commute with S_5."""
    if (a, b) not in _perm_cache:
        ids, _ = sector(a, b); n = len(ids); S = MS[REPS[ids]][:, PERMS5]; Bc, Ec = S//5, S % 5
        out = np.zeros((n, n), complex); cols = np.repeat(np.arange(n), 120)
        for kap, pi in zip(KAPPA, CYCLES):
            if kap == 0: continue
            rk = rank(5*Bc[:, :, pi] + Ec); w = kap*np.sqrt(NORD[REPS[ids]][:, None]/NORD[rk])/120.0
            out += project(rk.ravel(), cols, w.ravel().astype(complex), a, b, n, HST[ids])
        _perm_cache[(a, b)] = out
    return _perm_cache[(a, b)]
def Mblock(a, b):
    """the block M_nu of the moment operator on the sector nu = (a,b)"""
    n = len(sector(a, b)[0]); M0 = np.zeros((n, n), complex)
    for t in T:
        C, (a2, b2) = change_of_basis(t, a, b)
        assert np.allclose(C.conj().T @ C, np.eye(n), atol=1e-10)
        M0 += C.conj().T @ permutation_block(a2, b2) @ C/6
    return (M0 + M0.conj().T)/2

# ============================================================================= the cut 1|4
BIN4 = np.array([[comb(n, k) for k in range(5)] for n in range(29)], dtype=np.int64)
def rank4(rows):
    s = np.sort(rows, axis=-1); out = np.zeros(s.shape[:-1], dtype=np.int64)
    for k in range(4): out += BIN4[s[..., k] + k, k + 1]
    return out
MS4 = np.array(list(itertools.combinations_with_replacement(range(25), 4)), dtype=np.int64)
MS4 = MS4[np.argsort(rank4(MS4))]; assert (rank4(MS4) == np.arange(len(MS4))).all()
TOT4 = (PTS[MS4][:, :, 0].sum(axis=1) % 5)*5 + (PTS[MS4][:, :, 1].sum(axis=1) % 5)
CENT = np.nonzero(TOT4 == 0)[0]; NW = len(CENT); assert NW == 819                    # multisets with mean zero
CLOC = -np.ones(len(MS4), dtype=np.int64); CLOC[CENT] = np.arange(NW)
NORD4 = _orderings(MS4, 24)
def iota(a, b):
    """the isometry iota_nu from the sector nu = (a,b) to W"""
    ids, _ = sector(a, b); n = len(ids); s0 = MS[REPS[ids]]; P = np.zeros((NW, n), complex)
    mult = (s0[:, :, None] == s0[:, None, :]).sum(axis=2)
    for i in range(5):
        j = s0[:, i]; rest = np.delete(s0, i, axis=1); c = ((a//5 - j//5) % 5, (a % 5 - j % 5) % 5)
        beta = ((rest//5 + c[0][:, None]) % 5)*5 + (rest % 5 + c[1][:, None]) % 5
        row = CLOC[rank4(beta)]; assert (row >= 0).all()
        np.add.at(P, (row, np.arange(n)), Z5[(-dot(b, j)) % 5]/np.sqrt(5*HST[ids]*mult[:, i]))
    return P
def Knu(a, b):
    """K_nu |d> = (1/5) zeta^{b.(d-a)} |2a-d>"""
    K = np.zeros((25, 25), complex)
    for d in range(25):
        dd = (2*(a//5) - d//5) % 5*5 + (2*(a % 5) - d % 5) % 5
        K[dd, d] = Z5[(b//5*((d//5) - a//5) + (b % 5)*((d % 5) - a % 5)) % 5]/5
    return K

# ============================================================================= rotations and their characters
def fm(m, j, h): return (2*m*(3*(j*j + h*h) - 2*j*h)) % 5
def _rot_diff(m): return np.array([[Z5[(-HALF*fm(m, j, h)) % 5] for h in range(5)] for j in range(5)])/np.sqrt(5)
def _rot_W(m):
    """sqrt(5) times the compression of Y_m^{(x)4} (on the coordinate m) to the multisets with mean zero"""
    s0 = MS4[CENT]; JJ4 = np.array(list(itertools.product(range(5), repeat=4)))
    co = (s0//5) if m == 1 else (s0 % 5); other = (s0 % 5) if m == 1 else (s0//5)
    new = JJ4[None, :, :] + 0*co[:, None, :]; expo = np.zeros((NW, 625), dtype=np.int64)
    for i in range(4): expo += fm(m, new[:, :, i], co[:, None, i])
    codes = (5*new + other[:, None, :]) if m == 1 else (5*other[:, None, :] + new)
    rk = rank4(codes); loc = CLOC[rk]; keep = loc >= 0
    w = (Z5[expo % 5]/25.0*np.sqrt(NORD4[CENT][:, None]/NORD4[rk]))*np.sqrt(5)
    cols = np.repeat(np.arange(NW), 625).reshape(NW, 625); G = np.zeros((NW, NW), complex)
    np.add.at(G, (loc[keep], cols[keep]), w[keep]); return G
def char_basis(gens):
    """joint eigenbasis of two commuting unitaries whose sixth powers are scalars; returns the basis and the characters"""
    n = gens[0].shape[0]; projs = []
    for Gm in gens:
        G6 = np.linalg.matrix_power(Gm, 6); ph = G6[0, 0]/abs(G6[0, 0]); assert np.allclose(G6, ph*np.eye(n), atol=1e-8)
        Gt = Gm*np.exp(-1j*np.angle(ph)/6); pw = [np.eye(n, dtype=complex)]
        for _ in range(5): pw.append(pw[-1] @ Gt)
        projs.append([sum(np.exp(-2j*np.pi*j*k/6)*pw[j] for j in range(6))/6 for k in range(6)])
    cols = []; chars = []
    for k1 in range(6):
        for k2 in range(6):
            Pj = projs[0][k1] @ projs[1][k2]; w, v = np.linalg.eigh((Pj + Pj.conj().T)/2); sel = w > 0.5
            assert np.allclose(w[sel], 1, atol=1e-8) and np.allclose(w[~sel], 0, atol=1e-8)
            for c in range(sel.sum()): cols.append(v[:, sel][:, c]); chars.append((k1, k2))
    V = np.array(cols).T; assert V.shape == (n, n) and np.allclose(V.conj().T @ V, np.eye(n), atol=1e-9)
    return V, np.array(chars)

class Layout:
    """C_0 is block diagonal with respect to the 36 products of characters; its blocks are stored in one flat array."""
    def __init__(self, D, W0, chD, chW):
        self.D, self.W0, self.chD, self.chW = D, W0, chD, chW
        kD = chD[:, 0] % 6*6 + chD[:, 1] % 6; kW = chW[:, 0] % 6*6 + chW[:, 1] % 6
        csub = lambda x, y: ((x//6 - y//6) % 6)*6 + (x % 6 - y % 6) % 6
        cadd = lambda x, y: ((x//6 + y//6) % 6)*6 + (x % 6 + y % 6) % 6
        pairD = csub(kD[:, None], kD[None, :]); entD = csub(kW[None, :], kW[:, None])
        self.PAIRS = {}; self.ENTS = {}; self.OFF = {}; off = 0
        pairIdx = np.zeros((25, 25), dtype=np.int64); entIdx = np.zeros((NW, NW), dtype=np.int64)
        for dl in range(36):
            pi, pj = np.nonzero(pairD == dl); eu, ev = np.nonzero(entD == dl)
            self.PAIRS[dl] = (pi, pj); self.ENTS[dl] = (eu, ev)
            pairIdx[pi, pj] = np.arange(len(pi)); entIdx[eu, ev] = np.arange(len(eu)); self.OFF[dl] = off; off += len(pi)*len(eu)
        self.NFLAT = off; self.BLK = []; self.ROWS = []
        offs_of = np.array([self.OFF[d] for d in range(36)]); nent_of = np.array([len(self.ENTS[d][0]) for d in range(36)])
        for g in range(36):
            ii, uu = np.nonzero(cadd(kD[:, None], kW[None, :]) == g); dl = pairD[ii[:, None], ii[None, :]]
            self.BLK.append(offs_of[dl] + pairIdx[ii[:, None], ii[None, :]]*nent_of[dl] + entIdx[uu[:, None], uu[None, :]])
            self.ROWS.append((ii, uu))
        assert sum(b.size for b in self.BLK) == self.NFLAT and sum(len(r[0]) for r in self.ROWS) == 25*NW
    def sector_data(self, a, b):
        return self.D.conj().T @ Knu(a, b) @ self.D, self.W0.conj().T @ iota(a, b)
    def Xi(self, Cflat, Kp, E):
        """the block Xi_nu(C) for C = B C_0 B^dag:  E^dag A E  with  A_uv = sum_ij conj(K'_ij) (C_0)_{iu,jv}"""
        A = np.zeros((NW, NW), complex)
        for dl in range(36):
            pi, pj = self.PAIRS[dl]
            if len(pi) == 0: continue
            eu, ev = self.ENTS[dl]
            A[eu, ev] = np.conj(Kp[pi, pj]) @ Cflat[self.OFF[dl]:self.OFF[dl] + len(pi)*len(eu)].reshape(len(pi), len(eu))
        return E.conj().T @ A @ E
    def Xi_adjoint_add(self, Cflat, Kp, E, Lam, w):
        Gm = E @ Lam @ E.conj().T
        for dl in range(36):
            pi, pj = self.PAIRS[dl]
            if len(pi) == 0: continue
            eu, ev = self.ENTS[dl]
            Cflat[self.OFF[dl]:self.OFF[dl] + len(pi)*len(eu)] += w*np.outer(Kp[pi, pj], Gm[eu, ev]).ravel()
    def positive_part(self, Cflat):
        out = np.empty_like(Cflat)
        for idx in self.BLK:
            Bk = Cflat[idx]; w, v = np.linalg.eigh((Bk + Bk.conj().T)/2); out[idx] = (v*np.clip(w, 0, None)) @ v.conj().T
        return out
def positive_part(Z):
    w, v = np.linalg.eigh((Z + Z.conj().T)/2); return (v*np.clip(w, 0, None)) @ v.conj().T

REP1 = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)]
REPS25 = [(5*a1 + a2, 5*b1 + b2, (1 if (a1, b1) == (0, 0) else 6)*(1 if (a2, b2) == (0, 0) else 6))
          for (a1, b1) in REP1 for (a2, b2) in REP1]                                  # (a, b, size of the orbit of the sector)

# ============================================================================= step 2: the search
def save_state(path, lay, C0): np.savez(path, C0=C0, D=lay.D, W0=lay.W0, chD=lay.chD, chW=lay.chW)
def search(lay, target, niter, alpha, t0, save=None, Cinit=None):
    data = []
    for (a, b, w) in REPS25:
        Kp, E = lay.sector_data(a, b); data.append((w, Kp, E, Mblock(a, b)))
    print(f"  25 representative sectors prepared ({time.time()-t0:.0f}s); C_0 has {lay.NFLAT} entries in 36 blocks", flush=True)
    H = [target*np.eye(Mb.shape[0]) - Mb for (w, Kp, E, Mb) in data]
    Z = [h.copy() for h in H]; C = np.zeros(lay.NFLAT, complex); best = np.inf; Cbest = None
    if Cinit is not None:                                                              # continue from the matrix C_0 of an earlier run
        C = Cinit.astype(complex).copy(); Z = [h - lay.Xi(C, Kp, E) for h, (w, Kp, E, Mb) in zip(H, data)]
    for it in range(1, niter + 1):
        Cp = lay.positive_part(C); Zp = [positive_part(z) for z in Z]
        Ca = 2*Cp - C; Za = [2*zp - z for zp, z in zip(Zp, Z)]                         # reflections in the cones
        XCp = [lay.Xi(Cp, Kp, E) for (w, Kp, E, Mb) in data]; XC = [lay.Xi(C, Kp, E) for (w, Kp, E, Mb) in data]
        bound = max(np.linalg.eigvalsh(Mb + x)[-1] for (w, Kp, E, Mb), x in zip(data, XCp))
        if bound < best: best = bound; Cbest = Cp.copy()
        Cnew = Ca; Znew = []                                                           # reflection in the affine constraint
        for k, (w, Kp, E, Mb) in enumerate(data):
            Lam2 = H[k] - Za[k] - (2*XCp[k] - XC[k]); Znew.append(Za[k] + Lam2); lay.Xi_adjoint_add(Cnew, Kp, E, Lam2, w)
        C = (1 - alpha)*C + alpha*Cnew; Z = [(1 - alpha)*z + alpha*zn for z, zn in zip(Z, Znew)]
        if save and it % 20 == 0: save_state(save, lay, Cbest)
        if it <= 3 or it % 10 == 0 or it == niter:
            print(f"  iteration {it:4d}: largest eigenvalue on the 25 representatives {bound:.7f}, best so far {best:.7f}  ({time.time()-t0:.0f}s)", flush=True)
    return Cbest

# ============================================================================= step 4: direct evaluation on V (x) Sym^4 V
def direct_dual_term(lay, C0, x):
    """Tr[Y Gamma((xx^dag)^{(x)5})] = <psi|Y|psi>  for  psi = conj(x) (x) x^{(x)4}  and  Y = 1_mu (x) B C_0 B^dag / 5"""
    amp4 = np.sqrt(NORD4)*x[MS4].prod(axis=1)                                          # x^{(x)4} in the basis of multisets
    A4 = np.array([amp4[rank4(shift_codes(MS4[CENT], PTS[c]))] for c in range(25)])    # [mean c, centered multiset]
    total = 0.0; norm = 0.0
    for mu in range(25):
        Psi = np.zeros((25, NW), complex)
        for d in range(25):
            hd = (HALF*PTS[d]) % 5                                                     # d/2
            x1 = 5*((PTS[mu][0] + hd[0]) % 5) + (PTS[mu][1] + hd[1]) % 5              # position of the first tensor factor
            c = 5*((PTS[mu][0] - hd[0]) % 5) + (PTS[mu][1] - hd[1]) % 5               # mean of the other four
            Psi[d] = np.conj(x[x1])*A4[c]
        norm += np.linalg.norm(Psi)**2
        Phi = lay.D.conj().T @ Psi @ lay.W0.conj()                                      # coordinates in the basis B
        for idx, (ii, uu) in zip(lay.BLK, lay.ROWS):
            v = Phi[ii, uu]; total += (v.conj() @ C0[idx] @ v).real/5
    return total, norm

def final_test(lay, C0, t0, rng):
    mins = [np.linalg.eigvalsh((C0[idx] + C0[idx].conj().T)/2)[0] for idx in lay.BLK]
    Cg = np.empty_like(C0)                                                             # C_0 as a direct sum of Gram matrices
    for idx in lay.BLK:
        w, v = np.linalg.eigh((C0[idx] + C0[idx].conj().T)/2); F = v*np.sqrt(np.clip(w, 0, None)); Cg[idx] = F @ F.conj().T
    print(f"  C_0: smallest eigenvalue of the 36 blocks before clipping {min(mins):.1e}; Hilbert-Schmidt norm {np.linalg.norm(Cg):.3f}", flush=True)
    x = rng.standard_normal(25) + 1j*rng.standard_normal(25); x /= np.linalg.norm(x)
    lam = np.zeros((25, 25)); lamM = np.zeros((25, 25)); sM = sXi = sN = 0.0
    for a in range(25):
        for b in range(25):
            Kp, E = lay.sector_data(a, b); Mb = Mblock(a, b); X = lay.Xi(Cg, Kp, E); xi = sector_components(x, a, b)
            lam[a, b] = np.linalg.eigvalsh(Mb + X)[-1]; lamM[a, b] = np.linalg.eigvalsh(Mb)[-1]
            sM += (xi.conj() @ Mb @ xi).real; sXi += (xi.conj() @ X @ xi).real; sN += np.linalg.norm(xi)**2
        if a % 5 == 4: print(f"  total positions 0..{a}: largest eigenvalue so far {lam[:a + 1].max():.7f}  ({time.time()-t0:.0f}s)", flush=True)
    direct, norm = direct_dual_term(lay, Cg, x)
    return lam, lamM, (sN, sM, mean_G(x), sXi, direct, norm)

# ============================================================================= main
if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--iterations", type=int, default=260); ap.add_argument("--target", type=float, default=2.269694)
    ap.add_argument("--alpha", type=float, default=0.91); ap.add_argument("--save"); ap.add_argument("--load"); ap.add_argument("--init")
    args = ap.parse_args(); t0 = time.time(); rng = np.random.default_rng(2026); ok = True
    def check(name, cond, detail=""):
        global ok
        ok &= bool(cond); print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""), flush=True)

    print("Step 1. Sectors, rotations and character bases")
    dims = np.array([[len(sector(a, b)[0]) for b in range(25)] for a in range(25)])
    check("625 sectors: one of dimension 195 and 624 of dimension 190", dims[0, 0] == 195 and (dims == 190).sum() == 624 and dims.sum() == NMS)
    GD = [np.kron(_rot_diff(1), np.eye(5)), np.kron(np.eye(5), _rot_diff(2))]; GW = [_rot_W(1), _rot_W(2)]
    check("the four generators of the rotations are unitary and symmetric, and the two pairs commute",
          all(np.allclose(g.conj().T @ g, np.eye(len(g)), atol=1e-10) and np.allclose(g, g.T, atol=1e-12) for g in GD + GW)
          and np.allclose(GD[0] @ GD[1], GD[1] @ GD[0], atol=1e-10) and np.allclose(GW[0] @ GW[1], GW[1] @ GW[0], atol=1e-10))
    if args.load or args.init:
        f = np.load(args.load or args.init); lay = Layout(f["D"], f["W0"], f["chD"], f["chW"]); C0 = f["C0"]
        print(f"  matrix C_0 and bases read from {args.load or args.init}")
    else:
        D, chD = char_basis(GD); W0, chW = char_basis(GW); lay = Layout(D, W0, chD, chW)
    off = max(np.linalg.norm(V.conj().T @ g @ V - np.diag(np.diag(V.conj().T @ g @ V))) for g, V in ((GD[0], lay.D), (GD[1], lay.D), (GW[0], lay.W0), (GW[1], lay.W0)))
    check("the bases B_1 (size 25) and B_2 (size 819) are unitary and diagonalize the generators",
          np.allclose(lay.D.conj().T @ lay.D, np.eye(25), atol=1e-9) and np.allclose(lay.W0.conj().T @ lay.W0, np.eye(NW), atol=1e-9) and off < 1e-8, f"off-diagonal part {off:.1e}")
    print(f"  ({time.time()-t0:.0f}s)")

    if not args.load:
        print(f"Step 2. Approximate solution of the reduced dual SDP: {args.iterations} iterations with H = {args.target} - M and relaxation {args.alpha}")
        C0 = search(lay, args.target, args.iterations, args.alpha, t0, args.save, C0 if args.init else None)
        if args.save:
            save_state(args.save, lay, C0); print(f"  saved to {args.save}")

    print("Step 3. Test on all 625 sectors (the rotation symmetry is not used)")
    lam, lamM, (sN, sM, mG, sXi, direct, norm) = final_test(lay, C0, t0, rng)
    thr = CONST - 0.5*np.log(5)
    print(f"  largest eigenvalue of M (the SDP value without the constraint Gamma(X) >= 0): {lamM.max():.4f}")
    print(f"  largest eigenvalue of M + Gamma^*(Y) (an upper bound for the SDP value): {lam.max():.7f}")
    check(f"the largest eigenvalue of M + Gamma^*(Y) is below the threshold {CONST} - (1/2) ln 5 = {thr:.7f}", lam.max() < thr,
          f"s_1 >= {CONST - lam.max():.6f} > (1/2) ln 5 = {0.5*np.log(5):.6f}")
    print(f"  the SDP bound of Lemma 1 is {BOUND}: this run is " + ("below it" if lam.max() < BOUND else f"above it by {lam.max() - BOUND:.1e} (more iterations are needed to reproduce the last digits)"))
    print("Step 4. Consistency on a random product vector x")
    check("the sector components of x^{(x)5} have total norm one", abs(sN - 1) < 1e-10, f"{sN:.12f}")
    check("sum_nu <xi_nu|M_nu|xi_nu> is the flag average of g", abs(sM - mG) < 1e-9, f"{sM:.10f} and {mG:.10f}")
    check("sum_nu <xi_nu|Xi_nu(C)|xi_nu> = Tr[Y Gamma(X_x)], computed directly on V (x) Sym^4 V", abs(sXi - direct) < 1e-8*max(1, abs(direct)) and abs(norm - 1) < 1e-10,
          f"{sXi:.10f} and {direct:.10f}")
    check("weak duality at x: flag average of g <= <x^5|M + Gamma^*(Y)|x^5> <= largest eigenvalue", mG <= sM + sXi + 1e-9 <= lam.max() + 2e-9, f"{mG:.6f} <= {sM + sXi:.6f} <= {lam.max():.6f}")
    print(("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED") + f"   ({time.time()-t0:.0f}s)")
    sys.exit(0 if ok else 1)
