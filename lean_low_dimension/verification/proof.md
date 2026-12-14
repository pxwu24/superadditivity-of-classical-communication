# Mathematical and software correspondence

## What is certified

Let A denote the exact target M + J*Q. Positivity of Q is enforced by its definition as a scaled Gram matrix after a change of coordinates. The one-sided inequality needs only a positive decomposition of the slack, up to a small operator-norm error. The upper bound 2.269711 is deliberately rounded up. No claim of dual optimality is made.

For each label, let M̂, T̂ and Ĥ be the rounded moment block, rounded contraction and rounded product RR†. Let t̂ be the rounded value of 2.26971. The following identity explains the signs in the Lean interface.

```text
Aν + RR† − 2.26971 I
  = (Mν − M̂) + (Tν − T̂) + (M̂ + T̂ + Ĥ − t̂ I)
    + ((RR† − Ĥ) + (t̂ − 2.26971) I).
```

The third term is the negative of the residual computed by the checker. The component test is invariant under that sign. The four terms are bounded by the following quantities, using the acceptance threshold in place of the smaller observed defect.

| Term | Upper bound from the direct test | Allowance in FinalCertificate.BlockChecks |
|---|---:|---:|
| Moment | 2226 × 10⁻¹² | 10⁻⁷ |
| Contraction | 4487 × 10⁻¹² | 2 × 10⁻⁷ |
| Computed residual | 11351 × 10⁻¹² | 1.2 × 10⁻⁸ after conversion from entries |
| Final product and scalar rounding | 1 × 10⁻¹² | 10⁻⁹ |

The sum of the unrounded bounds is below 18064 × 10⁻¹². Independent upward rounding in the table costs an extra unit. The larger allowances used in Lean sum to 313 × 10⁻⁹, which still fits in the 10⁻⁶ margin.

## Identification of the blocks

1. `entries._canonical` enumerates the lexicographically first multisets of each translation orbit with a prescribed total. `_reps` retains the ones compatible with the character. The normalized vectors in the section on 625 sectors are columns of the sector inclusion U. Their outer products sum to the appropriate Fourier projector. Their total size is 118755.
2. `entries._Sector.collect` bins the target phase including the bra phase. `_flag_one` compresses each permutation at the identity flag, with all 120 orderings counted. The Hermitian check multiplies the bin counts by the source orbit size, then compares with the conjugate transpose modulo the sole rational relation among fifth roots. `_rotation` implements the gate in the moment formula. These changes of basis remain necessary even though averaging the **witness** over rotations has been eliminated.
3. `check.embed` constructs the relative-coordinate isometry, combining repeated terms before rounding. `check.parity` constructs L. `grid.Witness` uses the exact integers in the basis and the positive factors. `dc` and `wc` specify only the fixed grouping of columns. The sparsity condition at (i,u),(j,v) is dc[j] − dc[i] = wc[u] − wc[v] modulo 6 after dividing the stored characters by two.
4. `fixed.contract` sums exactly the nonzero Gram locations for each (u,v). Each group has at most 625 possible (i,j) pairs. `check.check_sector` uses Eᵀ conjugated times A first and then E. The contraction and the moment are tested against fresh slack factors on all labels. The code checks the exact count of 625 labels and the dimension of each block.
5. The columns span invariant subspaces by the phase transformations in the supplement. This identifies the actual U, Aν with the hypotheses `covers` and `intertwines` of `FiveQubit.FinalCertificate.Checks`. A separate proof of the concrete instantiation of these equalities inside Lean is still needed for full formal verification.

## Integer safety and independent checks

- In `entries.py`, orbit codes are below 25⁵, and each phase bin comes from at most 625 terms for a Fourier gate. The absolute weighted count for the base moment is at most 120 × 527202. Multiplying by any orbit size of at most 3000 is safe in signed 64 bits. The largest denominator used before conversion to Python integers is at most 3000 × 1200000². Radical and sign determinations then use arbitrary-size integers.
- Every input to a real or complex product in `fixed.c` is checked below 2⁵⁷ in absolute value. For contractions, the packed Gram entries are checked once when packed, and the companion matrix is checked on every call. There are at most 1638 signed real products per component. Thus the sum of absolute values is below 2¹²⁵. Signed 128-bit arithmetic suffices including the positive half-grid addition. The conversion to signed 64 bits checks the output magnitude first. Use the compiler and host assumptions listed in the README.
- The same input and output bounds hold for the proposed triangular factors. At most 390 products and a scaled slack numerator enter a proposal step. The positive pivot and range tests are explicit. No accuracy estimate for a proposed factor is needed because the residual is recomputed.
- Intermediate sums of six rounded matrices, the slack and the final residual fit in signed 64 bits. A Gram entry rounded upward in units of 2⁻¹⁵ has numerator at most 2²⁴. Row sums have at most 600 squares, so the row fits in a signed 64-bit integer. The overall sum uses Python integers.
- `test.py` compares the C matrix products to Python arbitrary-precision arithmetic on both dense and sparse rows, including a maximum inner dimension of 819. It tests guards and signed ties, checks 1200 radical combinations with independently evaluated rational intervals, and reproduces 103 contractions by directly reading the original factors. These are debugging checks. The verification of all sectors uses `check.py`.


## Lean interface

The new entry points are in `lean/FiveQubit/`.

- `ParityCross.lean` proves `Parity.cross_block` for arbitrary relative matrices in the displayed sector coordinates.
- `FinalCertificate.lean` proves `witness_psd` unconditionally. The implications `block_bound`, `full_bound`, `mean_entropy` and `certify` make their matrix hypotheses explicit. The unaveraged proof does not invoke the 25-orbit shortcut.
- `FinalRates.lean` proves signed rounding and dot-product bounds, rational error ceilings, and `FinalCertificate.stronger`. Its conclusions about entropy and rates depend on `FinalCertificate.SDPBound`, which also follows from `FinalCertificate.Checks data`. The general results about the scalar inequality, two-use input and gap identity remain unconditional.
- The kernel does not read `cycles.npz`, execute the C or Python implementation or trust its output as an axiom. A closed Lean proof would require checked data and a proof relating every concrete sector matrix and error bound to these hypotheses. The implementation, the mathematical identification on pages 2–3 and the norm propagation on page 4 remain open to conventional peer review.


## Two lower witnesses

The product input in `product.py` is stored as 25 integer pairs. The sign test uses the exact ordering of real elements in the fifth cyclotomic field. Its lower and upper comparisons are strict. Together with the global upper certificate, it bounds the possible difference between the SDP and the product maximum. It says nothing about the location of an entropy minimizer.

The dense real vector in `check.without_ppt` belongs to the zero displacement sector. Its Rayleigh quotient is computed by unbounded integer arithmetic on the rounded moment matrix. The comparison subtracts the entire conservative moment error. This excludes obtaining the required upper bound by simply dropping PPT at the specified level and with the same objective.
