module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
@[expose] public section
open Matrix Finset WithLp
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal
variable {I : Type*} [Fintype I] [DecidableEq I]

def mass {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem norm_le_by_mass (A : Matrix I I ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x, mass (A *ᵥ x) ≤ c^2 * mass x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hnorm (v : EuclideanSpace ℂ I) : ‖v‖^2 = mass (ofLp v) := v.norm_sq_eq
  constructor
  · intro ha x
    let v := toLp 2 x
    have h := (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).2 h
    rw [mul_pow, hnorm, hnorm] at hh
    exact hh
  · intro h
    apply T.opNorm_le_bound hc
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    rw [mul_pow, hnorm, hnorm]
    exact h (ofLp v)

private theorem pair_mass (A B : Matrix I I ℂ) (x y : I → ℂ) :
    mass (fromBlocks A 0 0 B *ᵥ Sum.elim x y) = mass (A *ᵥ x) + mass (B *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec]
  simp [mass, Fintype.sum_sum_type, Function.comp_def]

theorem block_pair_norm (A B : Matrix I I ℂ) : ‖fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  let D := fromBlocks A 0 0 B
  have hc : 0 ≤ max ‖A‖ ‖B‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hmass (x y : I → ℂ) : mass (Sum.elim x y) = mass x + mass y := by
    simp [mass, Fintype.sum_sum_type]
  apply le_antisymm
  · apply (norm_le_by_mass D _ hc).2
    intro z
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have hz : z = Sum.elim x y := by funext p; cases p <;> rfl
    rw [hz, hmass]
    change mass (fromBlocks A 0 0 B *ᵥ Sum.elim x y) ≤ _
    rw [pair_mass, mul_add]
    apply add_le_add
    · exact (norm_le_by_mass A _ hc).1 (le_max_left _ _) x
    · exact (norm_le_by_mass B _ hc).1 (le_max_right _ _) y
  · apply max_le
    · apply (norm_le_by_mass A _ (norm_nonneg D)).2
      intro x
      have h := (norm_le_by_mass D _ (norm_nonneg D)).1 le_rfl (Sum.elim x 0)
      change mass (fromBlocks A 0 0 B *ᵥ Sum.elim x 0) ≤ _ at h
      rw [pair_mass, hmass] at h
      simpa [mass] using h
    · apply (norm_le_by_mass B _ (norm_nonneg D)).2
      intro x
      have h := (norm_le_by_mass D _ (norm_nonneg D)).1 le_rfl (Sum.elim 0 x)
      change mass (fromBlocks A 0 0 B *ᵥ Sum.elim 0 x) ≤ _ at h
      rw [pair_mass, hmass] at h
      simpa [mass] using h

theorem conjugate_norm (A : Matrix I I ℂ) : ‖A.map (starRingEnd ℂ)‖ = ‖A‖ := by
  have ub (M : Matrix I I ℂ) : ‖M.map (starRingEnd ℂ)‖ ≤ ‖M‖ := by
    apply (norm_le_by_mass _ _ (norm_nonneg M)).2
    intro x
    have hm (y : I → ℂ) : mass (star y) = mass y := by simp [mass]
    have hvec : (M.map (starRingEnd ℂ)) *ᵥ x = star (M *ᵥ star x) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.star_def, mul_comm]
    rw [hvec, hm, ← hm x]
    exact (norm_le_by_mass M _ (norm_nonneg _)).1 le_rfl _
  refine le_antisymm (ub A) ?_
  have h := ub (A.map (starRingEnd ℂ))
  have hcancel : (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext; simp [Matrix.map_apply]
  rwa [hcancel] at h

#print axioms block_pair_norm
#print axioms conjugate_norm

private theorem mass_equiv {a b : Type*} [Fintype a] [Fintype b] (f : a ≃ b) (x : b → ℂ) :
    mass (x ∘ f) = mass x := f.sum_comp (fun i => ‖x i‖^2)

private theorem relabel_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (f : a ≃ b) (A : Matrix b b ℂ) : ‖A.submatrix f f‖ ≤ ‖A‖ := by
  apply (norm_le_by_mass _ _ (norm_nonneg _)).2
  intro x
  rw [Matrix.submatrix_mulVec_equiv, mass_equiv f, ← mass_equiv f.symm x]
  exact (norm_le_by_mass A ‖A‖ (norm_nonneg _)).1 le_rfl _

theorem relabel_norm {J : Type*} [Fintype J] [DecidableEq J]
    (e : J ≃ I) (M : Matrix I I ℂ) : ‖M.submatrix e e‖ = ‖M‖ := by
  refine le_antisymm (relabel_le e M) ?_
  simpa [Matrix.submatrix_submatrix] using relabel_le e.symm (M.submatrix e e)

end QECReal
