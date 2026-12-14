# Checking the dual certificate for Lemma 1

[Five-qubit channel and result guide](../README.md) · [Run the verifier](../README.md#numerical-verification) · [Lean hypotheses](../lean/FiveQubit/FinalCertificate.lean#L63)

## What is certified

In the notation of the Letter, we need a positive semidefinite $Y$ such that

```math
A=M+\Gamma^*(Y)\le 2.269711\,I .
```

The search in [rebuild.py](rebuild.py) generates a candidate. The verifier constructs $Y$ as a scaled Gram matrix after a change of coordinates, so positivity holds by construction. For the upper bound, [check.py](check.py) tests all 625 displacement sectors separately. It uses the target $t=2.26971$ and reserves $10^{-6}$ for the errors below. Feasibility suffices.

| Supplemental Material, Sections 2 and 4 | Implementation |
| --- | --- |
| $Z_\nu$ includes the sector in the symmetric space | The columns indexed by [`entries._reps`](entries.py) correspond to `Data.U` in Lean. |
| $P_\nu$ is the relative-coordinate isometry and $L_\nu$ is the parity operator | [`embed` and `parity`](check.py) |
| $O_1,O_2$ and $F_0,\ldots,F_{35}$ specify the dual solution | [`grid.Witness`](grid.py) reads `D` and `W` scaled by $2^{-45}$, and `F0` through `F35` scaled by $2^{-30}$. |
| $A_\nu=M_\nu+\Xi_\nu(C)$ | [`check_sector`](check.py#L103) calls the rounded moment `M` and the rounded contraction `T`. |
| $R_\nu R_\nu^\dagger$ approximates the slack | [`fixed.c`](fixed.c) proposes a factor. The verifier recomputes the product and checks its residual. |

Within a fixed sector, write $\Xi=\Xi_\nu(C)$ and $H=RR^\dagger$. Hats denote values on the $2^{-48}$ grid. The identity used in [`BlockChecks`](../lean/FiveQubit/FinalCertificate.lean#L63) is

```math
\begin{aligned}
A_\nu+H-tI
&=(M_\nu-\widehat M_\nu)+(\Xi-\widehat\Xi)\\
&\quad+(\widehat M_\nu+\widehat\Xi+\widehat H-\widehat t I)\\
&\quad+\bigl(H-\widehat H+(\widehat t-t)I\bigr).
\end{aligned}
```

The third term is the negative of the verifier's residual. This sign change preserves absolute values. The verifier requires each real and imaginary component to have magnitude at most $2^{-35}$. The table gives operator-norm bounds using this acceptance threshold.

| Term | Upper bound from the direct test | Allowance in FinalCertificate.BlockChecks |
|---|---:|---:|
| Moment | 2226 × 10⁻¹² | 10⁻⁷ |
| Contraction | 4487 × 10⁻¹² | 2 × 10⁻⁷ |
| Computed residual | 11351 × 10⁻¹² | 1.2 × 10⁻⁸ after conversion from entries |
| Final product and scalar rounding | 1 × 10⁻¹² | 10⁻⁹ |

The sum of the unrounded bounds is below 18064 × 10⁻¹². Independent upward rounding in the table costs an extra unit. The larger allowances used in Lean sum to 313 × 10⁻⁹, which still fits in the 10⁻⁶ margin.

## Identification of the blocks

1. `entries._canonical` enumerates the lexicographically first multisets of each translation orbit with a prescribed total. `_reps` retains the ones compatible with the character. The normalized vectors defined just before Lemma 6 are columns of the sector inclusion $Z_\nu$. Their outer products sum to the appropriate Fourier projector. Together the sectors have dimension 118,755.
2. `entries._Sector.collect` bins the target phase including the bra phase. `_flag_one` compresses each permutation at the identity flag, with all 120 orderings counted. The Hermitian check multiplies the bin counts by the source orbit size, then compares with the conjugate transpose modulo the sole rational relation among fifth roots. `_rotation` implements the gate in the moment formula. These changes of basis act on the moment operator. The verifier uses the witness directly in every sector.
3. `check.embed` constructs the relative-coordinate isometry, combining repeated terms before rounding. `check.parity` constructs $L_\nu$. `grid.Witness` constructs the Gram blocks from the integer arrays. `dc` and `wc` specify only the fixed grouping of columns. The sparsity condition at (i,u),(j,v) is dc[j] − dc[i] = wc[u] − wc[v] modulo 6 after dividing the stored characters by two.
4. `fixed.contract` sums exactly the nonzero Gram locations for each (u,v). Each group has at most 625 possible (i,j) pairs. `check.check_sector` evaluates the compression in the order $(E^\dagger A)E$, where `A` is the contraction before compression. The contraction and the moment are tested against fresh slack factors on all labels. The code checks the exact count of 625 labels and the dimension of each block.
5. The columns span invariant subspaces by the phase transformations in the supplement. This identifies $Z_\nu$ and $A_\nu$ with the hypotheses `covers` and `intertwines` of `FiveQubit.FinalCertificate.Checks`. A separate proof of the concrete instantiation of these equalities inside Lean is still needed for full formal verification.

## Integer safety and independent checks

- In `entries.py`, orbit codes are below 25⁵, and each phase bin comes from at most 625 terms for a Fourier gate. The absolute weighted count for the base moment is at most 120 × 527202. Multiplying by any orbit size of at most 3000 is safe in signed 64 bits. The largest denominator used before conversion to Python integers is at most 3000 × 1200000². Radical and sign determinations then use arbitrary-size integers.
- Every input to a real or complex product in `fixed.c` is checked below 2⁵⁷ in absolute value. For contractions, the packed Gram entries are checked once when packed, and the companion matrix is checked on every call. There are at most 1638 signed real products per component. Thus the sum of absolute values is below 2¹²⁵. Signed 128-bit arithmetic suffices including the positive half-grid addition. The conversion to signed 64 bits checks the output magnitude first. Use the compiler and host assumptions listed in the [README](../README.md#numerical-verification).
- The same input and output bounds hold for the proposed triangular factors. At most 390 products and a scaled slack numerator enter a proposal step. The positive pivot and range tests are explicit. No accuracy estimate for a proposed factor is needed because the residual is recomputed.
- Intermediate sums of six rounded matrices, the slack and the final residual fit in signed 64 bits. A Gram entry rounded upward in units of 2⁻¹⁵ has numerator at most 2²⁴. Row sums have at most 600 squares, so the row fits in a signed 64-bit integer. The overall sum uses Python integers.
- `test.py` compares the C matrix products to Python arbitrary-precision arithmetic on both dense and sparse rows, including a maximum inner dimension of 819. It tests guards and signed ties, checks 1200 radical combinations with independently evaluated rational intervals, and reproduces 103 contractions by directly reading the original factors. These are debugging checks. The verification of all sectors uses `check.py`.

## Lean interface

The following declarations in [the Lean project](../lean/FiveQubit/) describe the connection to Theorem 1.

- [ParityCross.lean](../lean/FiveQubit/ParityCross.lean#L93) proves `Parity.cross_block` for arbitrary relative matrices in the displayed sector coordinates.
- [FinalCertificate.lean](../lean/FiveQubit/FinalCertificate.lean#L39) proves `witness_psd` unconditionally. The implications `block_bound`, `full_bound`, `mean_entropy` and `certify` make their matrix hypotheses explicit. The unaveraged proof does not invoke the 25-orbit shortcut.
- [FinalRates.lean](../lean/FiveQubit/FinalRates.lean#L49) proves signed rounding and dot-product bounds, rational error ceilings, and `FinalCertificate.stronger`. Its conclusions about entropy and rates depend on `FinalCertificate.SDPBound`, which also follows from `FinalCertificate.Checks data`. The general results about the scalar inequality, two-use input and gap identity remain unconditional.
- [FinalLiftSectors.lean](../lean/FiveQubit/FinalLiftSectors.lean#L40) gives sufficient conditions for `Checks` in terms of sector coverage, commutation of the contraction, identification of the compressed matrices and the block tests.
- [FinalManuscript.lean](../lean/FiveQubit/FinalManuscript.lean#L51) derives Theorem 1 from the SDP bound, with additional entry points for a dual witness or sector checks.

The kernel does not read `proposal.npz` or execute the Python and C verifier. The identification of the concrete sector matrices (Supplement, Section 2) and the application of the rounding estimates to the computed arrays (Section 4) are external to the Lean proof. The matrix hypotheses above record the interface explicitly.

## Two lower witnesses

The product input in `product.py` is stored as 25 integer pairs. The sign test uses the exact ordering of real elements in the fifth cyclotomic field. Its lower and upper comparisons are strict. Together with the global upper certificate, it bounds the possible difference between the SDP and the product maximum. It says nothing about the location of an entropy minimizer.

The dense real vector in `check.without_ppt` belongs to the zero displacement sector. Its Rayleigh quotient is computed by unbounded integer arithmetic on the rounded moment matrix. The comparison subtracts the entire conservative moment error. This excludes obtaining the required upper bound by simply dropping PPT at the specified level and with the same objective.
