import FiveQubit.Obstruction
import FiveQubit.ChannelEq

/-! The overlap obstruction on a specific codeword, Eq. (S1).
For pure states the overlap is written as the trace of the two projections'
product. The sum is over ordered pairs of distinct errors. -/
noncomputable section
namespace FiveQubit.Gates
open Matrix Finset ZMod FiveQubit.Code
open scoped ComplexOrder

def noisy (ρ : State Site) : Block := noise (L * ρ.mat * Lᴴ)

private theorem noisy_entry (ρ : State Site) (t s : Flag) (b c e f : F) :
    noisy ρ (t,b,e) (s,c,f) =
      if t=s ∧ e=f then (30 : ℂ)⁻¹ * (single ρ t).mat b c else 0 := by
  rw [noisy, code_identity, appendMixed, Matrix.of_apply, ← active_eq, State.flagged_apply]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ZMod.card]
  split_ifs <;> simp_all
  ring

private theorem noisy_diag (ρ : State Site) (t : Flag) (b e : F) :
    (noisy ρ * noisy ρ) (t,b,e) (t,b,e) =
      (900 : ℂ)⁻¹ * ((single ρ t).mat * (single ρ t).mat) b b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single t]
  · rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single e]
    · simp only [noisy_entry, and_self, ite_true]
      ring
    · intro f _ hf
      simp [noisy_entry, Ne.symm hf]
    · simp
  · intro s _ hs
    simp [Fintype.sum_prod_type, noisy_entry, Ne.symm hs]
  · simp

theorem noisy_purity (ρ : State Site) :
    (noisy ρ * noisy ρ).trace.re = mean (fun t => purity (single ρ t)) / 30 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, noisy_diag,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, mean, purity]
  have h (x : ℂ) : (5 * ((900 : ℂ)⁻¹ * x)).re = x.re / 180 := by
    rw [show (5 * ((900 : ℂ)⁻¹ * x)) = x / (180 : ℝ) by push_cast; ring]
    rw [Complex.div_ofReal_re]
  simp only [Nat.cast_ofNat, Complex.re_sum, h, ← Finset.sum_div]
  ring

abbrev Errors := F × Flag × F

def imageMatrix (i : Errors) (ρ : State Site) : Block :=
  let E := errorGate i.2.1 i.1 i.2.2
  E * (L * ρ.mat * Lᴴ) * Eᴴ

def offDiagonal (ρ : State Site) : ℝ :=
  (∑ i : Errors, ∑ j : Errors, if i = j then 0 else
    (imageMatrix i ρ * imageMatrix j ρ).trace).re

private theorem sumImages (ρ : State Site) :
    (∑ i : Errors, imageMatrix i ρ) = (150 : ℂ) • noisy ρ := by
  simp only [noisy, noise, smul_smul, Fintype.sum_prod_type, imageMatrix,
    mul_inv_cancel₀ (show (150 : ℂ) ≠ 0 by norm_num), one_smul]

private theorem image_overlap_self (i : Errors) (ρ : State Site)
    (hp : ρ.mat * ρ.mat = ρ.mat) : (imageMatrix i ρ * imageMatrix i ρ).trace = 1 := by
  let E := errorGate i.2.1 i.1 i.2.2
  have he : Eᴴ * E = 1 := errorGate_unitary _ _ _
  let M := E * L
  have hm : Mᴴ * M = 1 := by
    rw [show M = E * L by rfl, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ, he, Matrix.one_mul, L_isometry]
  have hi : imageMatrix i ρ = M * ρ.mat * Mᴴ := by
    change E * (L * ρ.mat * Lᴴ) * Eᴴ = (E * L) * ρ.mat * (E * L)ᴴ
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hi, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ,
    ← Matrix.mul_assoc Mᴴ, hm, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc M, hp, Matrix.trace_mul_cycle, hm, Matrix.one_mul, ρ.tr_one]

theorem overlap_identity (ρ : State Site) (hp : ρ.mat * ρ.mat = ρ.mat) :
    offDiagonal ρ = 750 * mean (fun t => purity (single ρ t)) - 150 := by
  have h (i j : Errors) :
      (if i = j then (0:ℂ) else (imageMatrix i ρ * imageMatrix j ρ).trace) =
        (imageMatrix i ρ * imageMatrix j ρ).trace - if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j
      simp [image_overlap_self i ρ hp]
    · simp [he]
  simp only [offDiagonal, h, sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true,
    ← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, sumImages, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, sum_const, card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, smul_eq_mul]
  norm_num [Complex.mul_re, noisy_purity]
  ring

theorem ground_overlap : offDiagonal groundState = 200 := by
  have hg : groundState.mat * groundState.mat = groundState.mat := by
    change ground * ground = ground
    ext x y
    by_cases hx : x = (0,0) <;> by_cases hy : y = (0,0) <;>
      simp [Matrix.mul_apply, ground, hx, hy]
  rw [overlap_identity _ hg, ground_average_purity]
  norm_num


/-- Any bound on the off-diagonal sum on pure code inputs is at least 200. -/
theorem code_defect_obstruction (d : ℝ)
    (hd : ∀ ρ : State Site, ρ.mat * ρ.mat = ρ.mat → offDiagonal ρ ≤ d) :
    200 ≤ d := by
  rw [← ground_overlap]
  apply hd
  change ground * ground = ground
  ext x y
  by_cases hx : x = (0,0) <;> by_cases hy : y = (0,0) <;>
    simp [Matrix.mul_apply, ground, hx, hy]

#print axioms ground_overlap
#print axioms code_defect_obstruction
end FiveQubit.Gates
