import FiveQubit.Gates
import FiveQubit.State
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Flat states from bilinear phases over a prime field

D is the map z ↦ Dᵀ z into the dual of the discarded space. The
projection is exhibited as Q Qᴴ where Q consists of the phase-weighted
normalised indicators of the fibres of D. This proves its actual rank.
-/

noncomputable section
namespace FiveQubit.Flat
open Matrix ZMod AddChar Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
variable {p : ℕ} [Fact p.Prime]
variable {V U : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
  [AddCommGroup U] [Module (ZMod p) U] [Fintype U]

private theorem cancel (L : U →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) :
    ∑ w, stdAddChar (L w) = 0 := by
  apply sum_eq_zero_of_ne_one (ψ := stdAddChar.compAddMonoidHom L.toAddMonoidHom)
  intro h
  apply hL
  ext x
  change L x = 0
  by_contra hx
  apply isPrimitive_stdAddChar p hx
  apply AddChar.eq_one_iff.mpr
  intro a
  change stdAddChar (L x * a) = 1
  rw [mul_comm, ← smul_eq_mul, ← L.map_smul]
  exact AddChar.eq_one_iff.mp h _

variable (D : V →ₗ[ZMod p] (U →ₗ[ZMod p] ZMod p)) (φ : V → ZMod p) (ψ : U → ZMod p)
open scoped Classical

def amp : Matrix V U ℂ := Matrix.of fun x u =>
  Gates.scale (Fintype.card V * Fintype.card U) * stdAddChar (φ x + ψ u + D x u)

def rho : Matrix V V ℂ := amp D φ ψ * (amp D φ ψ)ᴴ

theorem entry (x y : V) :
    rho D φ ψ x y =
      if D x = D y then (Fintype.card V : ℂ)⁻¹ * stdAddChar (φ x - φ y) else 0 := by
  have h (u : U) : amp D φ ψ x u * star (amp D φ ψ y u) =
      (((Fintype.card V : ℂ) * Fintype.card U)⁻¹ * stdAddChar (φ x - φ y)) *
        stdAddChar ((D x - D y) u) := by
    simp only [amp,of_apply,star_mul,Gates.star_phase,LinearMap.sub_apply]
    rw [← Nat.cast_mul, ← Gates.scale_sq, mul_assoc _ (stdAddChar (φ x - φ y)),
      ← map_add_eq_mul, show φ x - φ y + (D x u - D y u) =
        (φ x + ψ u + D x u) + -(φ y + ψ u + D y u) by abel, map_add_eq_mul stdAddChar (φ x + ψ u + D x u) (-(φ y + ψ u + D y u))]
    ring
  unfold rho
  simp only [Matrix.mul_apply,conjTranspose_apply,h,← Finset.mul_sum]
  by_cases he : D x = D y
  · have hu : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [he,ite_true,sub_self,LinearMap.zero_apply,map_zero_eq_one,sum_const,card_univ,
      nsmul_eq_mul,mul_one,_root_.mul_inv_rev]
    linear_combination ((Fintype.card V : ℂ)⁻¹ * stdAddChar (φ x - φ y)) * inv_mul_cancel₀ hu
  · rw [cancel _ (sub_ne_zero.mpr he),mul_zero,ite_eq_right he]

omit [Fintype U] in
theorem sizes : Fintype.card D.range * Fintype.card D.ker = Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := D.range),
      Module.card_eq_pow_finrank (K := ZMod p) (V := D.ker),
      Module.card_eq_pow_finrank (K := ZMod p) (V := V),
      ← pow_add,D.finrank_range_add_finrank_ker]

private def fibre (x : V) : {y // D y = D x} ≃ D.ker where
  toFun y := ⟨y.val - x, LinearMap.mem_ker.mpr (by rw [map_sub,y.property,sub_self])⟩
  invFun z := ⟨z.val + x, by rw [map_add, LinearMap.mem_ker.mp z.property,zero_add]⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv z := Subtype.ext (add_sub_cancel_right _ _)

def Q : Matrix V D.range ℂ := Matrix.of fun x v =>
  if D x = v.val then Gates.scale (Fintype.card D.ker) * stdAddChar (φ x) else 0

omit [Fintype U] in
theorem orthonormal : (Q D φ)ᴴ * Q D φ = 1 := by
  ext v w
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases h : v = w
  · subst w
    rw [ite_eq_left rfl]
    obtain ⟨x,hx⟩ := v.property
    have he (y : V) : (Q D φ)ᴴ v y * Q D φ y v =
        if D y = D x then (Fintype.card D.ker : ℂ)⁻¹ else 0 := by
      simp only [conjTranspose_apply,Q,of_apply,hx]
      split_ifs
      · rw [star_mul,Gates.star_phase, mul_comm _ (star _),
            mul_mul_mul_comm, Gates.scale_sq, ← map_add_eq_mul, neg_add_cancel, map_zero_eq_one, mul_one]
      · simp
    simp only [he, ← sum_filter, sum_const, ← Fintype.card_subtype, nsmul_eq_mul,
      Fintype.card_congr (fibre D x)]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro y _
    simp only [conjTranspose_apply,Q,of_apply]
    split_ifs with hv hw
    · exact (h (Subtype.ext (hv.symm.trans hw))).elim
    all_goals simp


def projection : Matrix V V ℂ := Q D φ * (Q D φ)ᴴ

omit [Fintype U] in
theorem idempotent : projection D φ * projection D φ = projection D φ := by
  unfold projection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q D φ)ᴴ, orthonormal, Matrix.one_mul]

omit [Fintype U] in
theorem hermitian : (projection D φ)ᴴ = projection D φ := by
  simp [projection]

omit [Fintype U] in
theorem rank : (projection D φ).rank = p ^ Module.finrank (ZMod p) D.range := by
  unfold projection
  rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self,
    orthonormal, Matrix.rank_one,
    Module.card_eq_pow_finrank (K := ZMod p) (V := D.range), ZMod.card]

theorem scaled : rho D φ ψ = (Fintype.card D.range : ℂ)⁻¹ • projection D φ := by
  ext x y
  rw [entry, Matrix.smul_apply, smul_eq_mul, projection, Matrix.mul_apply]
  let v : D.range := ⟨D x, x, rfl⟩
  rw [Finset.sum_eq_single v]
  · have he : v.val = D x := rfl
    simp only [conjTranspose_apply,Q,of_apply,he,ite_true]
    by_cases h : D x = D y
    · rw [ite_eq_left h,ite_eq_left h.symm,star_mul,Gates.star_phase]
      rw [← sizes D,Nat.cast_mul,_root_.mul_inv_rev, sub_eq_add_neg, map_add_eq_mul]
      have hc := Gates.scale_sq (Fintype.card D.ker)
      linear_combination -((Fintype.card D.range : ℂ)⁻¹ *
        stdAddChar (φ x) * stdAddChar (-(φ y))) * hc
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),star_zero,mul_zero,mul_zero]
  · intro w _ h
    have he : D x ≠ w.val := fun hh => h (Subtype.ext hh.symm)
    simp only [Q,of_apply,ite_eq_right he,zero_mul]
  · simp

/-- The general flat-state lemma, including the rank of the orthogonal projection. -/
theorem flat :
    ∃ P : Matrix V V ℂ, Pᴴ = P ∧ P * P = P ∧ P.rank = p ^ Module.finrank (ZMod p) D.range ∧
      rho D φ ψ = ((p : ℂ) ^ Module.finrank (ZMod p) D.range)⁻¹ • P := by
  refine ⟨projection D φ, hermitian D φ, idempotent D φ, rank D φ, ?_⟩
  rw [scaled, Module.card_eq_pow_finrank (K := ZMod p) (V := D.range),ZMod.card,Nat.cast_pow]

end FiveQubit.Flat

#print axioms FiveQubit.Flat.entry
#print axioms FiveQubit.Flat.flat

