import SingleDefect
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The zero-defect characterization and the Hamming bound for perfectly
distinguished errors, in a basis of the code. -/
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {d n : ℕ} [NeZero d] [NeZero n]

omit [Fintype κ] [Nonempty κ] [DecidableEq κ] [NeZero d] [NeZero n] in
theorem gram_entry (E : κ → Matrix (Fin n) (Fin d) ℂ) (x : Fin d → ℂ) (i j : κ) :
    ((errorVectors E x)ᴴ * errorVectors E x) i j = star x ⬝ᵥ (((E i)ᴴ * E j) *ᵥ x) := by
  change star (E i *ᵥ x) ⬝ᵥ (E j *ᵥ x) = _
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

private theorem matrix_zero_of_unit_quadratic (M : Physical d)
    (h : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 → star x ⬝ᵥ (M *ᵥ x) = 0) : M = 0 := by
  let T := Matrix.toEuclideanLin M
  have hu (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) : inner ℂ v (T v) = 0 := by
    have hh := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hv
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hh
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact h _ hh
  have hT : T = 0 := (inner_map_self_eq_zero T).mp <| by
    intro v
    apply inner_eq_zero_symm.mpr
    by_cases hv : v = 0
    · simp [hv]
    let r : ℂ := (‖v‖ : ℂ)⁻¹
    have hr : r ≠ 0 := by simp [r, hv]
    have hrv : ‖r • v‖ = 1 := norm_smul_inv_norm hv
    have hrv' := hu (r • v) hrv
    simpa [map_smul, inner_smul_left, inner_smul_right, hr] using hrv'
  apply Matrix.toEuclideanLin.injective
  simpa [T] using hT

/-- Proposition 1(2). In code coordinates the compression of the relative
error is `(E i)ᴴ * E j`. -/
theorem defect_zero_iff (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) :
    knillLaflammeDefect E = 0 ↔ ∀ i j, (E i)ᴴ * E j = if i=j then 1 else 0 := by
  classical
  constructor
  · intro hz i j
    by_cases hij : i=j
    · subst j; simp [hE]
    simp only [ite_eq_right hij]
    apply matrix_zero_of_unit_quadratic
    intro x hx
    let G := (errorVectors E x)ᴴ * errorVectors E x
    have hrow (i : κ) : 0 ≤ rowOverlap G i :=
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have h₁ : Complex.normSq (G i j) ≤ rowOverlap G i :=
      Finset.single_le_sum (fun l (_ : l ∈ univ.erase i) => Complex.normSq_nonneg (G i l))
        (by simp [Ne.symm hij])
    have h₂ : rowOverlap G i ≤ gramDeviation E x := Finset.single_le_sum
      (fun l (_ : l ∈ (univ : Finset κ)) => hrow l) (mem_univ i)
    have h₃ := deviation_le_defect_sq E hE x hx
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h₃
    have hzero := Complex.normSq_eq_zero.mp (le_antisymm ((h₁.trans h₂).trans h₃) (Complex.normSq_nonneg _))
    exact (gram_entry E x i j).symm.trans hzero
  · intro hKL
    let X := {x : Fin d → ℂ // star x ⬝ᵥ x = 1}
    have : Nonempty X := ⟨⟨Pi.single 0 1, by classical simp [dotProduct, Pi.single_apply]⟩⟩
    have hfun : (fun y : X => gramDeviation E y.val) = fun _ => 0 := by
      funext y
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [gram_entry, hKL, hij]
    change Real.sqrt (sSup (Set.range (fun y : X => gramDeviation E y.val))) = 0
    rw [hfun]
    simp

/-- The columns of all the error isometries form one orthonormal family
when the defect vanishes. Its cardinality cannot exceed the physical dimension. -/
theorem hamming_bound_of_defect_zero (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (hz : knillLaflammeDefect E = 0) :
    Fintype.card κ * d ≤ n := by
  let F : Matrix (Fin n) (κ × Fin d) ℂ := fun a p => E p.1 a p.2
  have hKL := (defect_zero_iff E hE).1 hz
  have hF : Fᴴ * F = 1 := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change ((E i)ᴴ * E j) a b = (1 : Matrix (κ × Fin d) (κ × Fin d) ℂ) (i,a) (j,b)
    rw [hKL]
    by_cases hij : i=j
    · subst j; simp [Matrix.one_apply]
    · simp [hij]
  have h := (Matrix.rank_mul_le_right Fᴴ F).trans F.rank_le_card_height
  rw [hF, Matrix.rank_one] at h
  simpa using h

#print axioms defect_zero_iff
#print axioms hamming_bound_of_defect_zero

end QECVerification
