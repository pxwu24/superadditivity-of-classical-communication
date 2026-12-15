# Low dimensional constructions to superadditivity of classical communication over quantum channels

**Hao-Chung Cheng · Benjamin Lovitz · Peixue Wu** · [arXiv:2612.22733](https://arxiv.org/abs/2612.22733) [quant-ph]

**How small can a quantum channel be if entangling its inputs increases the rate of classical communication?** [Hastings](https://arxiv.org/abs/0809.3972) showed in 2009 that a random channel construction can exhibit this effect. For years it remained unclear whether the effect could occur with just a few input qubits. An [earlier code construction](../lean_arXiv_2612.06131/README.md) gave a violation of minimum output entropy additivity on 50 qubits.

**Five input qubits suffice.** We give an explicit channel $\Phi:M_{32}\to M_{30}$. Entangling inputs in pairs achieves a higher rate than any product-state code, even with collective decoding. The gain exceeds **0.000822 bits per channel use**.

```math
\frac{\chi_{\max}(\Phi)}{\ln 2}
< 1.160142
< \frac{1}{2}\log_2 5
\le \frac{\mathcal C(\Phi)}{\ln 2}.
```

The Letter uses natural logarithms. Dividing by $\ln 2$ converts the rates to bits per use. Whether fewer than five input qubits suffice remains open.

[NumPy example](example.py) · [General framework](#general-framework) · [Result guide](#result-guide) · [Lean proofs](#lean-proofs) · [Numerical verification](#numerical-verification)

## The five-qubit channel

Label the first 25 basis states by $\lvert r,h\rangle=\lvert 5r+h\rangle$, with $r,h\in\mathbb F_5$. The output consists of a classical flag $i=0,\ldots,5$ and a five-level system $B$. Write $\omega=e^{2\pi\mathrm{i}/5}$ and compute all five-level labels modulo 5.

The construction uses one gate $J$ and a relabeling $R$ for the seven remaining input levels.

```math
\langle y\vert J\vert h\rangle =
\frac{\omega^{2(y^2+yh+h^2)}}{\sqrt{5}},
\qquad
R=\sum_{s=25}^{31}\lvert s-25\rangle\langle s\rvert .
```

For each flag $i$ and $u\in\mathbb F_5$, define the $30\times32$ matrix

```math
K_{i,u}=\frac{1}{\sqrt{6}}\sum_{r,h\in\mathbb F_5}
\langle r+u\vert J^i\vert h\rangle
\,\lvert i,r-u\rangle\langle r,h\rvert .
```

The **60 Kraus operators** are $K_{i,u}$ and $K_{i,u}R$. Equations (2)–(4) of the Letter give

```math
\Phi(\rho)=\sum_{i=0}^{5}\sum_{u\in\mathbb F_5}
K_{i,u}\bigl(\rho+R\rho R^\dagger\bigr)K_{i,u}^\dagger .
```

One can implement this channel in three steps.

1. Measure whether the input lies in the first 25 levels. On the other outcome, use $R$ to move levels $25,\ldots,31$ to $0,\ldots,6$, preserving coherence within that subspace.
2. Choose $i$ uniformly from the six flags, apply $J^i$ to the second register, then send $(r,y)$ to $(b,u)=(2r-y,y-r)$ by two controlled subtractions. Call this circuit $U_i$.
3. Return $i$ and the register $B$ holding $b$. Discard the register $E$ holding $u$.

The sender chooses an input without knowing which of the six splittings will occur. The receiver learns the splitting from the flag.

### What survives two uses?

For a message $(m,n)\in\mathbb F_5^2$, prepare the following state on the labeled levels of two copies.

```math
\lvert\Psi_{mn}\rangle=\frac{1}{25}
\sum_{r,h,t,k\in\mathbb F_5}
\omega^{rk+2ht+nr-mk}\,
\lvert r,h\rangle\otimes\lvert t,k\rangle .
```

Whatever flags $i,j$ arrive, the receiver can recover **one five-valued linear function** of the message with certainty. The receiver measures one Weyl observable on each retained register and adds the two outcome exponents modulo 5. The flag difference determines the symbol.

| $(j-i)\bmod 6$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Recovered symbol | $m$ | $4m-n$ | $3m-n$ | $-n$ | $2m-n$ | $m-n$ |

For example, equal flags always reveal $m$. With uniform messages, each column gives a uniform symbol. Coding across independent pairs achieves rates arbitrarily close to $\tfrac{1}{2}\log_2 5$ bits per use. Entanglement is needed only within each pair.

**Why the phase $2ht$ matters.** Replace $2ht$ by $cht$ in $\lvert\Psi_{00}\rangle$ to obtain $\lvert\Omega_c\rangle$. The $2\times2$ matrix coupling retained and discarded labels in the phase has determinant $(1+c^2)(\alpha_i\alpha_j-2)$ with $(\alpha_0,\ldots,\alpha_5)=(0,-1,1,0,-1,1)$. Since $2^2=-1$ in $\mathbb F_5$, choosing $c=\pm2$ makes the determinant vanish. The matrix itself is always nonzero, so its rank is one for **all 36 flag pairs**. Each conditional output is then flat of rank five.

| Two-use input on the labeled levels | Conditional output on $BB'$ | Mean entropy in nats |
| --- | --- | --- |
| Ordinary maximally entangled state $\frac{1}{5}\sum_{a=0}^{24}\lvert a,a\rangle$ | Pure for 6 flag pairs, maximally mixed for 30 | $\frac{5}{3}\ln 5$ |
| $\lvert\Omega_2\rangle=\lvert\Psi_{00}\rangle$ | Five eigenvalues of $1/5$ for every flag pair | $\ln 5$ |

[example.py](example.py) builds the matrices, checks Kraus completeness and reproduces both rows with NumPy. It also exposes `phi(rho)` and `message(m, n)`. Run `python example.py` from this directory after installing NumPy.

### Theorem 1

Let $s_N$ be the minimum, over pure inputs on the labeled levels, of the mean entropy of the retained registers conditioned on the $N$ flags. Relabeling the seven extra levels leaves the set of possible outputs unchanged at every tensor power. The flags are uniform. Averaging over independent Weyl shifts on the first register of each input makes the joint retained state maximally mixed for every flag sequence. Consequently,

```math
S_{\min}(\Phi^{\otimes N})=N\ln 6+s_N,\qquad
\chi_{\max}(\Phi^{\otimes N})=N\ln 5-s_N .
```

The one-copy estimate gives $s_1\ge 0.805289$. The phased input above gives $s_2\le\ln 5$. Together they yield the same strict gap for the two quantities.

```math
\begin{aligned}
2S_{\min}(\Phi)-S_{\min}(\Phi^{\otimes 2})
&=\chi_{\max}(\Phi^{\otimes 2})-2\chi_{\max}(\Phi)\\
&=2s_1-s_2\ge 1.610578-\ln 5>0.001140 .
\end{aligned}
```

This is a gain of more than **0.001644 bits per pair**, or **0.000822 bits per use**.

## General framework

### From a code to a channel

The six circuits define a 25-dimensional code in $\mathbb C^6\otimes\mathbb C^5\otimes\mathbb C^5$. Its encoder and 150 equally likely unitary errors, indexed by $l=0,\ldots,5$ and $q,p\in\mathbb F_5$, are

```math
L=\frac{1}{\sqrt{6}}\sum_{i=0}^5\lvert i\rangle\otimes U_i,\qquad
T_{l,q,p}=Z_6^l\otimes I_B\otimes W_E(q,p).
```

Here $Z_6\lvert j\rangle=e^{2\pi\mathrm{i}j/6}\lvert j\rangle$ and $W(q,p)\lvert z\rangle=\omega^{p(z+q/2)}\lvert z+q\rangle$, with $1/2=3$ in $\mathbb F_5$. Averaging the six phases dephases the flag. Averaging the 25 Weyl operators depolarizes $E$. Discarding this maximally mixed register gives the channel $\mathcal N:M_{25}\to M_{30}$ on the labeled levels.

This code has rate $25/150=1/6$ and squared Knill–Laflamme defect at least $200$. The [earlier criterion](../lean_arXiv_2612.06131/README.md) requires defect at most one. Even the bound from mean purity reaches at most $\ln(15/7)<\tfrac{1}{2}\ln 5$. The new criterion uses higher moments for one copy and the rank of a single entangled output for two copies.

### Proposition 1 · Nonadditivity criterion

Let $L$ encode $k$ logical dimensions and let $E_\alpha$ describe the noise. Write $K_\alpha=E_\alpha L$ for the Kraus operators of the logical channel $\mathcal M:M_k\to M_D$. Define

```math
G_x=\bigl[\langle K_\alpha x,K_\beta x\rangle\bigr]_{\alpha,\beta},
\qquad
R(V)=\dim\mathrm{span}\{K_\beta V K_\alpha^{\mathsf T}\}_{\alpha,\beta}.
```

- **One copy.** Find a polynomial $f$ with $f(0)=0$ and $f(t)\le -t\ln t$ on the positive eigenvalues of all $G_x$. If $\mathrm{Tr}\,f(G_x)\ge\ell$ for every unit vector $x$, then $S_{\min}(\mathcal M)\ge\ell$. The Gram matrix and the output have the same positive eigenvalues.
- **Two copies.** Find one unitary $V$ with $R(V)\le R$. On $k^{-1/2}\sum_a \lvert a\rangle\otimes V\lvert a\rangle$ the output has rank $R(V)$, so $S_{\min}(\mathcal M^{\otimes2})\le\ln R$.

Thus **$2\ell>\ln R$** gives entropy nonadditivity. If a finite family of input unitaries acts by output unitaries and its uniform average sends every output to $I_D/D$, then $\chi_{\max}(\mathcal M^{\otimes N})=N\ln D-S_{\min}(\mathcal M^{\otimes N})$ for every $N$. The same criterion gives superadditivity of Holevo information.

For $\mathcal N$, the two numbers are $\ell=\ln 6+0.805289$ and $R=36\cdot 5=180$.

### Proposition 2 · Semidefinite relaxation

For a degree-$r$ polynomial, write $\mathrm{Tr}\,f(G_x)$ as the expectation of a Hermitian operator $F$ on $x^{\otimes r}$. At level $n\ge r$, minimize the lifted objective over states on $\mathrm{Sym}^n(\mathbb C^k)$ with positive partial transpose (PPT) across the first factor. The resulting bound $\ell_n$ satisfies

```math
\ell_n\le\min_{\lVert x\rVert=1}\mathrm{Tr}\,f(G_x)
\le\ell_n+\frac{4kr}{n}\lVert F\rVert .
```

At each level, $\ell_n\ge\ell$ is equivalent to the existence of a positive semidefinite $Y$ with $F_n-\ell I\ge\Gamma_n^*(Y)$, where $F_n$ is the lifted operator and $\Gamma_n$ is the partial transpose after inclusion. Thus any strict lower bound admits a finite-level certificate. The five-qubit example uses the first available level, $n=r=5$.

### Lemma 1 · The one-copy bound

For each retained state $\sigma$, the scalar inequality of Proposition 3 in the supplement gives $S(\sigma)\ge 3.075-g(\sigma)$, where

```math
g(\sigma)=10.3384\,\mathrm{Tr}\,\sigma^2-18.289\,\mathrm{Tr}\,\sigma^3
+17.5592\,\mathrm{Tr}\,\sigma^4-6.5336\,\mathrm{Tr}\,\sigma^5 .
```

Write $\sigma_i(x)$ for the retained state given flag $i$ and input $x$. The moment operator $M$ has expectation $\frac{1}{6}\sum_i g(\sigma_i(x))$ on $x^{\otimes5}$. Let $\Gamma$ denote partial transpose on the first factor after the symmetric-space inclusion. The dual certificate is

```math
Y\ge0,\qquad M+\Gamma^*(Y)\le 2.269711\,I .
```

This bounds the mean of $g$ for every pure labeled input, giving $s_1\ge 3.075-2.269711=0.805289$. Weyl symmetry splits the 118,755-dimensional space into one block of dimension 195 and 624 of dimension 190. The integer verifier checks all 625 blocks.

The [exact product-vector check](verification/product.py) places the objective above $2.26968158$. Hence the relaxation loses less than $0.00002942$ for this polynomial. Dropping the PPT constraint raises the optimum above $3.707103$, too large to establish the required bound.

## Result guide

The links point to declarations under the `FiveQubit` namespace. The first table follows the Letter. The second follows the four sections of the Supplemental Material.

| Letter | Statement | Lean entry points |
| --- | --- | --- |
| Equations (2)–(4) | Gate powers, seven relabeled levels and the full Kraus formula | [`FinalGate.power`](lean/FiveQubit/FinalGate.lean#L40) · [`Fold.R_entry`](lean/FiveQubit/FinalFoldCore.lean#L47) · [`FinalGate.letter_formula`](lean/FiveQubit/FinalFoldLetter.lean#L32) |
| **Theorem 1** | Equal gaps, strict inequalities and rate bounds | [`Manuscript.TheoremOne`](lean/FiveQubit/FinalManuscript.lean#L41) · [`Manuscript.main`](lean/FiveQubit/FinalManuscript.lean#L51) |
| Proposition 1 | Gram bound, two-copy rank and twirling at every tensor power | [`one_copy`](lean/FiveQubit/FinalGeneral.lean#L105) · [`output_rank`](lean/FiveQubit/FinalGeneral.lean#L184) · [`two_copy`](lean/FiveQubit/FinalGeneral.lean#L202) · [`chi_uses`](lean/FiveQubit/FinalGeneralOrbit.lean#L193) |
| Proposition 2 | Relaxation error and dual certificates under the hypotheses described below | [`estimate_of_resolution`](lean/FiveQubit/FinalGeneralResolution.lean#L194) · [`hierarchy`](lean/FiveQubit/FinalGeneralSDP.lean#L190) |
| Lemma 1 | The concrete SDP bound, the dual implication and the single-use estimate | [`SDPBound`](lean/FiveQubit/FinalCertificate.lean#L141) · [`from_dual`](lean/FiveQubit/FinalCertificate.lean#L146) · [`of_sdp`](lean/FiveQubit/FinalCertificate.lean#L149) |

| Supplement | What to check | Sources |
| --- | --- | --- |
| §1 · Lemmas 2–4 | Powers of $J$, Weyl covariance and the code test | [Powers](lean/FiveQubit/FinalGateGauss.lean#L100) · [Covariance](lean/FiveQubit/Covariance.lean#L78) · [150 errors](lean/FiveQubit/Code.lean#L120) · [Code test](lean/FiveQubit/FinalPurityTensor.lean#L134) |
| §1 · All tensor powers | Equality of output sets and the formulas for $S_{\min}$ and $\chi_{\max}$ | [`range_tensor`](lean/FiveQubit/FinalFold.lean#L47) · [`min_eq_n`](lean/FiveQubit/FinalFoldBranches.lean#L133) · [`chi_nats_pure`](lean/FiveQubit/FinalFoldPure.lean#L62) |
| §2 · Proposition 3 and Lemma 5 | Limits of the purity bound, scalar inequality and moment operator | [Purity](lean/FiveQubit/FinalPurityBarrier.lean#L164) · [Scalar bound](lean/FiveQubit/FinalScalar.lean#L54) · [Moment lift](lean/FiveQubit/FinalLift.lean#L93) · [Cycle formula](lean/FiveQubit/FinalLiftClass.lean#L192) |
| §2 · Lemmas 6–8 | Sector projectors, inclusion and the blocks of the dual operator | [Resolution](lean/FiveQubit/Sectors.lean#L144) · [Sector isometry](lean/FiveQubit/ParityBlock.lean#L155) · [Cross terms](lean/FiveQubit/ParityCross.lean#L93) · [Concrete matrices](verification/proof.md#identification-of-the-blocks) |
| §3 · Lemma 9 | Flat states, the determinant and the output spectrum | [`flat`](lean/FiveQubit/FinalPairFlat.lean#L149) · [`determinant`](lean/FiveQubit/FinalPair.lean#L32) · [`output_spectrum`](lean/FiveQubit/FinalPairAmplitude.lean#L97) |
| §3 · Communication | State preparation, measurement, reliable codes and the ordinary Bell input | [`preparation`](lean/FiveQubit/FinalPairPrep.lean#L19) · [`readout`](lean/FiveQubit/FinalPair.lean#L135) · [`reliable`](lean/FiveQubit/FinalGateDecoder.lean#L50) · [`bell`](lean/FiveQubit/FinalPair.lean#L148) |
| §4 · Numerical verification | Rational error ceilings and the 625 separate sector tests | [`ceilings`](lean/FiveQubit/FinalRates.lean#L49) · [`BlockChecks`](lean/FiveQubit/FinalCertificate.lean#L63) · [Integer verifier](verification/check.py) |

## Lean proofs

Start with [FinalManuscript.lean](lean/FiveQubit/FinalManuscript.lean). Its flags follow the order $J^0,\ldots,J^5$ of the Letter for one and two uses. [`FinalGate.idx`](lean/FiveQubit/FinalGateDefs.lean#L14) translates to the internal enumeration. Lean's `minOutput` uses nats, while `chi` and `Manuscript.C` use bits. Thus the formal gap identity multiplies the Holevo difference by $\ln 2$.

- **Independent of the SDP.** [`Letter.same_gap`](lean/FiveQubit/FinalTheorem.lean#L27) identifies the two gaps. [`Manuscript.two_copy`](lean/FiveQubit/FinalManuscript.lean#L32) proves the entropy upper bound and the achievable rate lower bound. The definition of `C` uses regularized Holevo information. The [coding argument](lean/FiveQubit/FinalGateDecoder.lean#L50) also proves the existence of reliable codes for the classical channel induced by the two-use measurement.
- **From Lemma 1 to Theorem 1.** `Manuscript.main` takes `FinalCertificate.SDPBound` as its only hypothesis. One may instead supply [a dual inequality](lean/FiveQubit/FinalManuscript.lean#L55) or [the sector checks](lean/FiveQubit/FinalManuscript.lean#L58). The Python/C verifier checks the numerical data separately. Lean does not read the witness arrays. The [correspondence with the concrete matrices](verification/proof.md#lean-interface) explains which identifications remain outside the kernel.
- **General hierarchy.** For Proposition 2, the Lean results state the hypotheses on the resolutions of the identity, the lifted optimum, the comparison estimate and dual attainment. The five-qubit proof uses a feasible dual point at level five and requires no optimality assertion.

With Git and [elan](https://github.com/leanprover/elan) installed, start in `lean_low_dimension/`. The [Lean toolchain](lean/lean-toolchain) and [Mathlib revision](lean/lakefile.toml) are pinned.

```sh
cd lean
lake update
lake exe cache get
lake build FiveQubit
lake env lean FiveQubit.lean
lake env lean --run tools/Replay.lean
```

[FiveQubit.lean](lean/FiveQubit.lean) audits all 111 proof modules for unexpected axioms and prints the main hypotheses. The optional [kernel replay](lean/tools/Replay.lean) rechecks the compiled project declarations.

## Numerical verification

Start again in `lean_low_dimension/`. Use 64-bit Python 3.10 or later on a little-endian machine and leave assertions enabled. The following commands check the source hashes, run the NumPy example and perform the exact elementary checks, including all 900 message and flag combinations.

```sh
python integrity.py
python -m pip install -r verification/requirements.txt
python example.py
cd verification
python check.py --elementary
```

**To reproduce Lemma 1**, stay in `verification/`. The repository supplies the search and verification programs. The precomputed witness arrays are omitted. Generate a candidate locally with SciPy. The verifier compiles [fixed.c](verification/fixed.c) using Clang or GCC with signed 128-bit integer support.

```sh
python -m pip install -r search-requirements.txt
python rebuild.py --out proposal.npz
python check.py --factors proposal.npz --csv reproduced.csv
python test.py --factors proposal.npz
```

1. [`rebuild.py`](verification/rebuild.py) searches in floating point and saves dyadic factors. Different platforms can produce different candidates. If necessary, increase `--iterations` above the default of 260.
2. [`check.py`](verification/check.py) verifies the candidate in integer arithmetic with explicit rounding bounds. A successful full run prints `PASS: 625/625, total dimension 118755. No rotation average.` Only the full check establishes the numerical upper bound. The elementary and sample modes skip all or part of this step.
3. [`test.py`](verification/test.py) checks the arithmetic routines independently. The optional [`compare.py`](verification/compare.py) compares a report with the original SHA-256 digest. A different feasible witness can pass every sector check and produce a different digest.

See [the arithmetic and error estimates](verification/proof.md) for the proof details. The [independent channel checks](independent/five_qubit_checks.py) and [independent SDP search](independent/five_qubit_sdp_check.py) provide additional diagnostics. Floating-point optimization estimates play no role in the certified gap.
