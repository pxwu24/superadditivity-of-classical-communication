import DetectorObjective
import Mathlib.Analysis.Convex.Mul

open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace QECDetector

theorem testPoly_convex (m : ℕ) : ConvexOn ℝ univ (testPoly m) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [testPoly, QECBudget.evenSum, smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h := (even_two_mul j).convexOn_pow.2 (Set.mem_univ (theta m*x)) (Set.mem_univ (theta m*y)) ha hb hab
  change (a*(theta m*x) + b*(theta m*y))^(2*j) ≤ _ at h
  have hd := div_le_div_of_nonneg_right h (show 0 ≤ ((2*j).factorial:ℝ) by positivity)
  convert hd using 1 <;> try simp only [smul_eq_mul]
  all_goals ring

theorem testPoly_increasing (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    testPoly m u ≤ testPoly m v := by
  unfold testPoly QECBudget.evenSum
  apply sum_le_sum
  intro j _
  rw [mul_pow, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _)
    ((even_two_mul j).pow_nonneg _)) (by positivity)

/-- Jensen's inequality on a cap. Only its normalized first moment of the
signed quadratic form is needed, avoiding an independence claim about residual coordinates. -/
theorem test_lower_cap {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (E : Set Ω) (hE : MeasurableSet E) (hp : μ E ≠ 0)
    (Y : Ω → ℝ) (hI : Integrable Y μ) (hP : Integrable (fun x => testPoly m (Y x)) μ)
    (hmean : (0.287:ℝ) ≤ ⨍ x in E, Y x ∂μ) :
    μ.real E * testPoly m 0.287 ≤ ∫ x, testPoly m (Y x) ∂μ := by
  have hc : Continuous (testPoly m) := by unfold testPoly QECBudget.evenSum; fun_prop
  have hj := (testPoly_convex m).map_set_average_le hc.continuousOn isClosed_univ hp
    (measure_ne_top _ _) (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hI.integrableOn hP.integrableOn
  have hb := (testPoly_increasing m (by norm_num) hmean).trans hj
  rw [average_eq, smul_eq_mul, measureReal_restrict_apply_univ] at hb
  have hr : 0 < μ.real E := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hh : μ.real E * testPoly m 0.287 ≤ ∫ x in E, testPoly m (Y x) ∂μ := by
    change _ ≤ (μ.real E)⁻¹ * _ at hb
    rwa [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm] at hb
  exact hh.trans (setIntegral_le_integral hP (Filter.Eventually.of_forall fun x => (testPoly_pos _ _).le))

end QECDetector
