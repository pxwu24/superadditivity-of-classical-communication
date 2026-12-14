import FiveQubit.One
import FiveQubit.Rates

/-!
# A purity obstruction to the old code criterion
The active computational input |00⟩ has two pure and four maximally mixed
conditional outputs.  The proof works with the exact branch matrices.
-/
noncomputable section
namespace FiveQubit.Gates
open Matrix Finset ZMod AddChar
open scoped ComplexOrder

def groundState : State Site := ⟨ground, ground_psd, ground_trace⟩

private theorem ground_product (t : Flag) (x y : Site) :
    (U t * ground) x y = if y = (0,0) then U t x (0,0) else 0 := by
  simp only [Matrix.mul_apply, ground, Matrix.of_apply, ite_and,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', mem_univ, ite_true]

private theorem reduced_entry (t : Flag) (x y : F) :
    (single groundState t).mat x y =
      ∑ e : F, U t (x,e) (0,0) * star (U t (y,e) (0,0)) := by
  simp only [single, groundState, State.keep, State.encode, Matrix.sum_apply, submatrix_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply]
  simp only [ground_product, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true,
    Matrix.conjTranspose_apply]

private theorem column_origin (t : Flag) (x e : F) :
    U t (x,e) (0,0) = if e = -x then gate t (-x) 0 else 0 := by
  change (if x + e = 0 then gate t (x + 2 * e) 0 else 0) = _
  by_cases h : e = -x
  · subst e
    rw [add_neg_cancel, show x + 2 * -x = -x by ring]
    simp
  · rw [ite_eq_right h, ite_eq_right (mt (add_eq_zero_iff_neg_eq.mp) (Ne.symm h))]

private theorem gate_modsq (t : Flag) (x : F) :
    gate t (-x) 0 * star (gate t (-x) 0) =
    if (coordinates t).2 = 0 then (if x = 0 then 1 else 0) else (5 : ℂ)⁻¹ := by
  by_cases h : (coordinates t).2 = 0
  · simp [gate,h]
  · simp only [gate, Matrix.of_apply, ite_eq_right h, star_mul, star_phase]
    rw [mul_assoc, ← mul_assoc (stdAddChar _), ← map_add_eq_mul, add_neg_cancel,
      map_zero_eq_one, one_mul, mul_comm]
    simpa using scale_sq 5

theorem single_ground_entry (t : Flag) (x y : F) :
    (single groundState t).mat x y =
      if x = y then
        (if (coordinates t).2 = 0 then (if x = 0 then 1 else 0) else (5 : ℂ)⁻¹)
      else 0 := by
  rw [reduced_entry]
  simp only [column_origin, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, neg_inj]
  by_cases h : x = y
  · subst y
    simp only [ite_true, gate_modsq]
  · simp [h]

def purity {ι : Type} [Fintype ι] (ρ : State ι) : ℝ :=
  (ρ.mat * ρ.mat).trace.re

theorem single_ground_purity (t : Flag) :
    purity (single groundState t) = if (coordinates t).2 = 0 then 1 else 1 / 5 := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, single_ground_entry,
    ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  by_cases h : (coordinates t).2 = 0
  · simp [h]
  · norm_num [h, ZMod.card, nsmul_eq_mul]

theorem ground_average_purity :
    mean (fun t => purity (single groundState t)) = 7 / 15 := by
  have h (t : Flag) : purity (single groundState t) =
      ((if t = 0 then 4/5 else 0) + (if t = 5 then 4/5 else 0)) + 1/5 := by
    have ht : ∀ t : Flag, (coordinates t).2 = 0 ↔ t = 0 ∨ t = 5 := by decide +kernel
    rw [single_ground_purity]
    simp only [ht]
    by_cases h₀ : t = 0
    · subst t
      norm_num [show (0 : Flag) ≠ 5 by decide]
    by_cases h₅ : t = 5
    · subst t
      norm_num [show (5 : Flag) ≠ 0 by decide]
    · simp [h₀,h₅]
  simp only [mean, h, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

theorem purity_obstruction :
    -Real.log (mean (fun t => purity (single groundState t))) < Real.log 5 / 2 := by
  rw [ground_average_purity, ← Real.log_inv]
  have h := Real.log_lt_log (show 0 < ((7 / 15 : ℝ)⁻¹) ^ 2 by norm_num)
      (show ((7 / 15 : ℝ)⁻¹) ^ 2 < 5 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

/-- Consequence of the code-ensemble purity identity in Supplemental Eq. (S1). -/
theorem defect_lower_bound (cSq : ℝ)
    (h : ∀ x : State Site, 750 * mean (fun t => purity (single x t)) - 150 ≤ cSq) :
    200 ≤ cSq := by
  have hx := h groundState
  rw [ground_average_purity] at hx
  linarith

#print axioms ground_average_purity
#print axioms purity_obstruction
end FiveQubit.Gates
