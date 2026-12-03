module
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.Linarith

/-! Parts of the two-use proof in the supplement.
We use column vectorization: the tensor factors are swapped relative to row vectorization.
All entropy quantities below are in nats. -/
public section
open scoped BigOperators Matrix Kronecker
open Matrix Finset

namespace QECC.Tensor

variable {N I : Type*} [Fintype N] [Fintype I]

/-- The tensor-product error acting on the vectorized code matrix. Scaling both
sides by the inverse square root of the rank gives the normalized witness. -/
theorem bell_error (A P B : Matrix N N ℂ) :
    ((B.map star) ⊗ₖ A) *ᵥ P.vec = (A * P * Bᴴ).vec :=
  Matrix.kronecker_mulVec_vec A P (B.map star)

/-- The witness passes both tests when the code matrix is an orthogonal projection. -/
theorem bell_passes (P : Matrix N N ℂ) (h : P.IsHermitian) (hp : P * P = P) :
    ((P.map star) ⊗ₖ P) *ᵥ P.vec = P.vec := by
  rw [bell_error, h.eq, hp, hp]

/-- Overlap of the unnormalized diagonal Bell images. -/
theorem diagonal_overlap (A B P : Matrix N N ℂ) (h : P.IsHermitian) :
    star (A * P * Aᴴ).vec ⬝ᵥ (B * P * Bᴴ).vec =
      ((A * P * Aᴴ) * (B * P * Bᴴ)).trace := by
  rw [Matrix.star_vec_dotProduct_vec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

/-- Trace versus Hilbert–Schmidt purity, proved without diagonalizing. -/
theorem trace_sq_le_dim_purity (B : Matrix N N ℂ) (h : B.IsHermitian) :
    B.trace.re ^ 2 ≤ Fintype.card N * (B * B).trace.re := by
  classical
  have ht : B.trace.re = ∑ i, (B i i).re := by simp [Matrix.trace, Matrix.diag]
  have he : (B * B).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij := h.apply j i
    change star (B i j) = B j i at hij
    rw [← hij, Complex.star_def, Complex.mul_conj]
    simp
  rw [ht, he]
  refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset N))
    (f := fun i => (B i i).re)).trans ?_
  simp only [Finset.card_univ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  have hd : (B i i).re ^ 2 ≤ Complex.normSq (B i i) := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (B i i).im]
  exact hd.trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B i j))
    (Finset.mem_univ i))

/-- The Bell Gram expectation is at least the dimension ratio. Only Hermiticity
and the common trace of the conjugates are needed. -/
theorem bell_overlap_ge_rate (P : I → Matrix N N ℂ) (d : ℝ) (hd : 0 < d)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I)
    (hP : ∀ i, (P i).IsHermitian) (htr : ∀ i, (P i).trace.re = d) :
    d / Fintype.card N ≤
      (∑ i, ∑ j, (P i * P j).trace.re) / ((Fintype.card I : ℝ)^2 * d) := by
  classical
  let B := ∑ i, P i
  have hB : B.IsHermitian := by
    change (∑ i, P i)ᴴ = ∑ i, P i
    simp [Matrix.conjTranspose_sum, fun i => (hP i).eq]
  have hBt : B.trace.re = Fintype.card I * d := by
    simp [B, Matrix.trace_sum, htr]
  have hBt2 : (B * B).trace.re = ∑ i, ∑ j, (P i * P j).trace.re := by
    simp [B, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_comm
  have h := trace_sq_le_dim_purity B hB
  rw [hBt, hBt2] at h
  have hn' : (0 : ℝ) < Fintype.card N := by exact_mod_cast hn
  have hk' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hk
  apply (div_le_div_iff₀ hn' (by positivity)).2
  nlinarith only [h]

/-- The trace averaging bound for the actual conjugated code matrices Pᵢ=UᵢPUᵢ†. -/
theorem bell_overlap_of_unitaries [DecidableEq N] (U : I → Matrix N N ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (P : Matrix N N ℂ) (hP : P.IsHermitian)
    (d : ℝ) (hd : 0 < d) (ht : P.trace.re = d)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) :
    d / Fintype.card N ≤
      (∑ i, ∑ j, ((U i * P * (U i)ᴴ) * (U j * P * (U j)ᴴ)).trace.re) /
        ((Fintype.card I : ℝ)^2 * d) := by
  apply bell_overlap_ge_rate (fun i => U i * P * (U i)ᴴ) d hd hn hk
  · intro i
    unfold Matrix.IsHermitian
    simp [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc]
  · intro i
    rw [Matrix.trace_mul_cycle, hU i, Matrix.one_mul, ht]

/-- After adjoining zeros, the two pure-state reductions have the same characteristic
polynomial. In particular all nonzero eigenvalues and their multiplicities agree. -/
theorem label_marginal_charpoly [DecidableEq N] [DecidableEq I] (V : Matrix N I ℂ) :
    Polynomial.X ^ Fintype.card I * (V * Vᴴ).charpoly =
      Polynomial.X ^ Fintype.card N * (Vᴴ * V).charpoly :=
  Matrix.charpoly_mul_comm' V Vᴴ

/-- The entropy cost of a heavy atom. This proof also covers a point mass.
In the manuscript the atoms are the eigenvalues of the diagonal-error Gram state. -/
theorem heavy_atom_entropy (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (a : I) (hk : 2 ≤ Fintype.card I) {r : ℝ}
    (hr : 1 / (Fintype.card I : ℝ) ≤ r) (ha : r ≤ p a) :
    (∑ i, Real.negMulLog (p i)) ≤ Real.qaryEntropy (Fintype.card I) (1-r) := by
  classical
  let s := (Finset.univ : Finset I).erase a
  let m : ℝ := (Fintype.card I : ℝ) - 1
  have hkr : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hm : 0 < m := by dsimp [m]; linarith
  have hcard : (s.card : ℝ) = m := by
    simp [s, m, Nat.cast_sub (show 1 ≤ Fintype.card I by omega)]
  have hrem : (∑ i ∈ s, p i) = 1 - p a := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset I)) p (Finset.mem_univ a)
    change (∑ i ∈ s, p i) + p a = _ at h
    linarith
  have hpa : p a ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ a)
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := s)
    (w := fun _ : I => m⁻¹) (p := p) (fun _ _ => inv_nonneg.mpr hm.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hm.ne'])
    (fun i _ => hp i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hrem] at hj
  have hmj := mul_le_mul_of_nonneg_left hj hm.le
  rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, Real.negMulLog_mul] at hmj
  have hmneg : m * Real.negMulLog m⁻¹ = Real.log m := by
    rw [Real.negMulLog, Real.log_inv]
    field_simp
  have rest : (∑ i ∈ s, Real.negMulLog (p i)) ≤
      (1 - p a) * Real.log m + Real.negMulLog (1 - p a) := by
    calc _ ≤ _ := hmj
         _ = _ := by
           rw [mul_add, mul_left_comm _ (1 - p a), hmneg, ← mul_assoc,
             mul_inv_cancel₀ hm.ne', one_mul]
  have first := Finset.sum_erase_add (s := (Finset.univ : Finset I))
    (fun i => Real.negMulLog (p i)) (Finset.mem_univ a)
  change (∑ i ∈ s, Real.negMulLog (p i)) + Real.negMulLog (p a) = _ at first
  calc
    _ ≤ Real.qaryEntropy (Fintype.card I) (1 - p a) := by
      rw [Real.qaryEntropy, Real.binEntropy_one_sub,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      push_cast
      change _ ≤ (1 - p a) * Real.log m + _
      linarith
    _ ≤ _ := (Real.qaryEntropy_strictMonoOn hk).monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Convert the distinguished-outcome entropy bound to the paper's binary
relative entropy. The case r=1 is included. -/
theorem qary_bound_eq_log_sub_divergence {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : 1 / (k : ℝ) ≤ r) (hr' : r ≤ 1) :
    Real.qaryEntropy k (1-r) = Real.log k -
      (r * Real.log (r / (1 / (k : ℝ))) +
       (1-r) * Real.log ((1-r) / (1 - 1 / (k : ℝ)))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkm : 0 < (k : ℝ) - 1 := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases hr'.eq_or_lt with rfl | hr1
  · simp
  rw [Real.qaryEntropy, Real.binEntropy_one_sub, Real.binEntropy]
  push_cast
  have hd : 1 - 1/(k : ℝ) = (k-1)/(k : ℝ) := by field_simp
  rw [hd, Real.log_div hr0.ne' (by positivity),
    Real.log_div (sub_pos.mpr hr1).ne' (div_pos hkm hk0).ne',
    Real.log_div hkm.ne' hk0.ne']
  simp only [one_div, Real.log_inv]
  ring

/-- Final two-use estimate from the manuscript's entropy-of-mixing step and
the spectrum of its diagonal group. The mixing inequality is an explicit hypothesis. -/
theorem two_use_of_mixing_bound (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (a : I) (hk : 2 ≤ Fintype.card I) {r S : ℝ}
    (hr : 1 / (Fintype.card I : ℝ) ≤ r) (ha : r ≤ p a)
    (hmix : S ≤ Real.log (Fintype.card I) / (Fintype.card I : ℝ) +
      (1 - 1 / (Fintype.card I : ℝ)) * (2 * Real.log (Fintype.card I)) +
      (∑ i, Real.negMulLog (p i)) / (Fintype.card I : ℝ)) :
    S ≤ 2 * Real.log (Fintype.card I) -
      (r * Real.log (r / (1 / (Fintype.card I : ℝ))) +
       (1-r) * Real.log ((1-r) / (1 - 1 / (Fintype.card I : ℝ)))) / Fintype.card I := by
  have hpa : p a ≤ 1 := hsum ▸ (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ a))
  have h := heavy_atom_entropy p hp hsum a hk hr ha
  rw [qary_bound_eq_log_sub_divergence hk hr (ha.trans hpa)] at h
  have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card I))
  refine hmix.trans ((add_le_add_right hdiv _).trans_eq ?_)
  ring

#print axioms bell_overlap_ge_rate
#print axioms bell_overlap_of_unitaries
#print axioms label_marginal_charpoly
#print axioms two_use_of_mixing_bound

end QECC.Tensor
