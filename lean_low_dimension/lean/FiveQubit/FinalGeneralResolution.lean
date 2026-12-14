import FiveQubit.FinalGeneralSDP
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A finite coherent-state resolution suffices for the hierarchy estimate.
Weights are absorbed into the last-factor vectors y. The two resolutions
are required only on the range of the given n-copy state. -/

open Matrix Finset FiveQubit.Dual
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace FiveQubit.GeneralSDP

variable {I D A : Type} [Fintype I] [Fintype D] [Fintype A] [DecidableEq I]

/-- Partial trace over the second tensor factor. -/
def marginal (X : Matrix (I × D) (I × D) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ d, X (i,d) (j,d)

def injectY (I : Type) [DecidableEq I] (y : D → ℂ) : Matrix (I × D) I ℂ :=
  Matrix.of fun p i => if p.1 = i then y p.2 else 0

def cond (X : Matrix (I × D) (I × D) ℂ) (y : D → ℂ) : Matrix I I ℂ :=
  (injectY I y)ᴴ * X * injectY I y

omit [DecidableEq I] in
theorem marginal_trace (X : Matrix (I × D) (I × D) ℂ) :
    (marginal X).trace = X.trace := by
  simp only [trace, diag_apply, marginal, Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq I] [Fintype I] in
theorem marginal_sum (X : A → Matrix (I × D) (I × D) ℂ) :
    marginal (∑ a, X a) = ∑ a, marginal (X a) := by
  ext i j
  simp only [marginal, Matrix.of_apply, Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem marginal_smul (X : Matrix (I × D) (I × D) ℂ) (r : ℝ) :
    marginal (r • X) = r • marginal X := by
  ext i j
  simp only [marginal, Matrix.of_apply, Matrix.smul_apply, smul_sum]

theorem marginal_product (X : Matrix (I × D) (I × D) ℂ) (y : D → ℂ)
    (B : Matrix I I ℂ) :
    marginal ((B ⊗ₖ projector y) * X) = B * cond X y := by
  have hp : B ⊗ₖ projector y = injectY I y * B * (injectY I y)ᴴ := by
    ext ⟨i,d⟩ ⟨j,e⟩
    simp [kroneckerMap_apply, projector, injectY, Matrix.mul_apply, mul_ite, ite_mul,
      apply_ite (starRingEnd ℂ), Matrix.vecMulVec_apply]
    ring
  have hc (Z : Matrix I (I × D) ℂ) : marginal (injectY I y * Z) = Z * injectY I y := by
    ext i j
    simp [marginal, injectY, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul]
    simp [mul_comm]
  rw [hp]
  simp only [cond, Matrix.mul_assoc, hc]

omit [DecidableEq I] in
theorem sandwich (x : I → ℂ) {B : Matrix I I ℂ} (hB : B.PosSemidef) :
    projector x * B * projector x = (projector x * B).trace.re • projector x := by
  have he : projector x * B * projector x = (projector x * B).trace • projector x := by
    unfold projector
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply,
      smul_eq_mul, sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  have ht : 0 ≤ (projector x * B).trace := by
    rw [Matrix.trace_mul_comm]
    unfold projector
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    exact hB.dotProduct_mulVec_nonneg x
  have hi : ((projector x * B).trace.re : ℂ) = (projector x * B).trace := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp ht).2
  rw [he]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, hi, smul_eq_mul]


/-- The two matrix moment identities imply the positive remainder and
the comparison mixture, with no trace-norm or dimension loss. -/
theorem comparison_of_moments (F : Matrix I I ℂ) (ξ : State I)
    (x : A → I → ℂ) (B : A → Matrix I I ℂ) (hB : ∀ a, (B a).PosSemidef)
    (hx : ∀ a, (projector (x a)).trace = 1)
    {δ m : ℝ} (hδ : 0 < δ)
    (h₀ : ∑ a, B a = ξ.mat)
    (h₁ : ∑ a, projector (x a) * B a = δ • ξ.mat)
    (hm : ∀ a, m ≤ (F * projector (x a)).trace.re) :
    Comparison F δ (F * ξ.mat).trace.re m := by
  let P := fun a => projector (x a)
  let w := fun a => (P a * B a).trace.re
  have hn (a : A) : 0 ≤ w a := trace_pair_nonneg (projector_psd _) (hB a)
  have hw : ∑ a, w a = δ := by
    unfold w P
    rw [← Complex.re_sum, ← trace_sum, h₁, trace_smul, ξ.tr_one, Complex.smul_re,
      Complex.one_re, smul_eq_mul, mul_one]
  let T := ∑ a, w a • P a
  have hT : T.PosSemidef :=
    posSemidef_sum _ fun a _ => (projector_psd _).smul (hn a)
  have htr : T.trace = (δ : ℂ) := by
    simp only [T, P, trace_sum, trace_smul, hx, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hw]
  let τ : State I := ⟨δ⁻¹ • T, hT.smul (inv_nonneg.mpr hδ.le), by
    rw [trace_smul, htr, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hδ.ne'⟩
  have ht : m ≤ (F * τ.mat).trace.re := by
    change m ≤ (F * (δ⁻¹ • T)).trace.re
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ hδ]
    have h := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (hm a) (hn a)
    rw [← sum_mul, hw, mul_comm δ] at h
    simp only [T, Matrix.mul_sum, Matrix.mul_smul, trace_sum, Complex.re_sum, trace_smul,
      Complex.smul_re, smul_eq_mul]
    exact h
  have hP (a : A) : (P a)ᴴ = P a := (projector_psd _).isHermitian.eq
  have h₂ : ∑ a, B a * P a = δ • ξ.mat := by
    have h := congrArg Matrix.conjTranspose h₁
    change (∑ a, P a * B a)ᴴ = _ at h
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, hP,
      fun a => (hB a).isHermitian.eq, Matrix.conjTranspose_smul, star_trivial,
      ξ.psd.isHermitian.eq] at h
    exact h
  let α := ξ.mat - δ • ξ.mat - δ • ξ.mat + T
  have hα : α.PosSemidef := by
    have hs (a : A) : ((B a - P a * B a - B a * P a) + w a • P a).PosSemidef := by
      have h := (hB a).mul_mul_conjTranspose_same (1 - P a)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
      have hw' : P a * B a * P a = w a • P a := sandwich (x a) (hB a)
      rw [hw'] at h
      convert h using 1
      abel
    have h := posSemidef_sum univ (fun a _ => hs a)
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h₀, h₁, h₂] at h
    exact h
  refine ⟨ξ,τ,α,hα,?_,?_,rfl,ht⟩
  · simp only [α, trace_add, trace_sub, trace_smul, ξ.tr_one, htr,
      Complex.add_re, Complex.sub_re, Complex.smul_re, Complex.one_re, Complex.ofReal_re,
      smul_eq_mul]
    ring
  · change δ • (δ⁻¹ • T - ξ.mat) = α - (1 - δ) • ξ.mat
    unfold α
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, sub_smul, one_smul]
    abel

/-- Apply the moment argument to a state supported in both resolutions.
For the symmetric-power application take x_a = φ_a^⊗r and
y_a = √(w_{n-r} p_a) φ_a^⊗(n-r) for a common finite cubature. -/
theorem comparison_of_resolution (F : Matrix I I ℂ) (X : State (I × D))
    (x : A → I → ℂ) (y : A → D → ℂ)
    (hx : ∀ a, (projector (x a)).trace = 1)
    {δ m : ℝ} (hδ : 0 < δ)
    (h₀ : (∑ a, (1 : Matrix I I ℂ) ⊗ₖ projector (y a)) * X.mat = X.mat)
    (h₁ : (∑ a, projector (x a) ⊗ₖ projector (y a)) * X.mat = δ • X.mat)
    (hm : ∀ a, m ≤ (F * projector (x a)).trace.re) :
    Comparison F δ (F * marginal X.mat).trace.re m := by
  let B := fun a => cond X.mat (y a)
  have hb (a : A) : (B a).PosSemidef := X.psd.conjTranspose_mul_mul_same _
  have he : ∑ a, B a = marginal X.mat := by
    rw [Matrix.sum_mul] at h₀
    have h := congrArg marginal h₀
    simp only [marginal_sum, marginal_product, Matrix.one_mul] at h
    exact h
  have hp : (marginal X.mat).PosSemidef := he ▸ posSemidef_sum univ (fun a _ => hb a)
  let ξ : State I := ⟨_,hp, (marginal_trace X.mat).trans X.tr_one⟩
  refine comparison_of_moments F ξ x B hb hx hδ he ?_ hm
  rw [Matrix.sum_mul] at h₁
  have h := congrArg marginal h₁
  simp only [marginal_sum, marginal_product, marginal_smul] at h
  exact h

omit [DecidableEq I] in
theorem trace_marginal [DecidableEq D] (F : Matrix I I ℂ) (X : Matrix (I × D) (I × D) ℂ) :
    ((F ⊗ₖ (1 : Matrix D D ℂ)) * X).trace = (F * marginal X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, marginal, Matrix.of_apply, Finset.mul_sum]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem ratio_pos {k r n : ℕ} (hr : r ≤ n) : 0 < ratio k r n := by
  apply prod_pos
  intro i _
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  exact sub_pos.mpr ((div_lt_one (by positivity : 0 < (n : ℝ) + (i : ℝ) + 1)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) i]))

/-- The quantitative upper error bound for arbitrary supported states. -/
theorem estimate_of_resolution [DecidableEq D] (F : Matrix I I ℂ) (hF : F.IsHermitian)
    (X : State (I × D)) (x : A → I → ℂ) (y : A → D → ℂ)
    (hx : ∀ a, (projector (x a)).trace = 1)
    {k r n : ℕ} (hn : 0 < n) (hr : r ≤ n) {m : ℝ}
    (h₀ : (∑ a, (1 : Matrix I I ℂ) ⊗ₖ projector (y a)) * X.mat = X.mat)
    (h₁ : (∑ a, projector (x a) ⊗ₖ projector (y a)) * X.mat = ratio k r n • X.mat)
    (hm : ∀ a, m ≤ (F * projector (x a)).trace.re) :
    m ≤ ((F ⊗ₖ (1 : Matrix D D ℂ)) * X.mat).trace.re +
      4 * ((k : ℝ) * r / n) * ‖F‖ := by
  rw [trace_marginal]
  exact estimate F hn hr hF
    (comparison_of_resolution F X x y hx (ratio_pos hr) h₀ h₁ hm)

end FiveQubit.GeneralSDP
