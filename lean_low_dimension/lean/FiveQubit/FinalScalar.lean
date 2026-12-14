import FiveQubit.FinalScalarDefs
import FiveQubit.FinalScalarBernstein
import FiveQubit.LogMinorant

/-!
Scalar entropy proposition of the final Letter.  The logarithm bound is
strict off one on the positive unit interval. We take the entropy summand
to be zero at zero, so the proof includes all rank-deficient states.
-/
noncomputable section
namespace FiveQubit.Final
open FiveQubit.LogMinorant Finset Real

theorem h_one : h 1 = 0 := by norm_num [h]

theorem strict_scalar {x : ℝ} (hx : 0 < x) (h1 : x < 1) : h x < -log x := by
  have hp := mul_pos (sub_pos.mpr h1) (quotient_positive hx.le h1)
  rw [← factorization] at hp
  apply lt_of_lt_of_le _ (log_minorant hx h1.le)
  apply (lt_div_iff₀ (D_pos hx.le)).mpr
  linarith only [hp]

theorem scalar_log {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : h x ≤ -log x := by
  rcases h1.eq_or_lt with rfl|hl
  · simp [h_one]
  exact (strict_scalar hx hl).le

theorem scalar_eq_iff {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    h x = -log x ↔ x = 1 := by
  constructor
  · intro he
    exact h1.eq_or_lt.resolve_right (fun hl => (strict_scalar hx hl).ne he)
  · rintro rfl
    simp [h_one]

theorem summand {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x*h x ≤ negMulLog x := by
  rcases hx.eq_or_lt with rfl|hl
  · simp
  rw [negMulLog_def]
  simpa only [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left (scalar_log hl h1) hl.le

theorem sum_h {I : Type} [Fintype I] (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * h (p i) = 3.075 - moment p := by
  have expand (x : ℝ) : x*h x = 3.075*x -
      (103384*x^2 - 182890*x^3 + 175592*x^4 - 65336*x^5) / 10000 := by
    unfold h
    norm_num
    ring
  unfold moment
  simp only [expand, sum_sub_distrib, sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hp, mul_one]

theorem scalar {I : Type} [Fintype I] [DecidableEq I] (ρ : State I) :
    3.075 ≤ ρ.entropy + moment ρ.eig := by
  rw [← sub_le_iff_le_add, ← sum_h ρ.eig ρ.eig_sum]
  apply sum_le_sum
  intro i hi
  exact summand (ρ.eig_nonneg i)
    ((single_le_sum (f := ρ.eig) (fun j _ => ρ.eig_nonneg j) hi).trans_eq ρ.eig_sum)

end FiveQubit.Final

#print axioms FiveQubit.Final.scalar_log
#print axioms FiveQubit.Final.scalar_eq_iff
#print axioms FiveQubit.Final.scalar
