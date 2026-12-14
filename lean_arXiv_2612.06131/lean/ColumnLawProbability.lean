module
public import ColumnLawPolar
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory Real ProbabilityTheory
open scoped ENNReal

theorem gammaRadius_eq (n : ℕ) : gammaRadius n = gammaMeasure ((n:ℝ)+1) 1 := by
  rw [gammaRadius, ← withDensity_indicator measurableSet_Ioi, gammaMeasure]
  apply withDensity_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  by_cases h : 0 < x
  · rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from h), gammaPDF_of_nonneg h.le]
    simp [gammaDensity, Gamma_nat_eq_factorial, mul_div_assoc, div_mul_eq_mul_div]
    ring
  · have hl : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
    simp [Set.indicator_of_notMem, h, gammaPDF_of_neg hl]

instance gammaProbability (n : ℕ) : IsProbabilityMeasure (gammaRadius n) := by
  rw [gammaRadius_eq]
  exact isProbabilityMeasure_gammaMeasure (by positivity) one_pos

theorem betaFraction_eq (n : ℕ) : betaFraction n = betaMeasure 1 ((n:ℝ)+1) := by
  rw [betaFraction, ← withDensity_indicator measurableSet_Ioo, betaMeasure]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases h : z ∈ Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem h, betaPDF_of_pos_lt_one h.1 h.2, betaDensity]
    congr 1
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    rw [beta, show 1+((n:ℝ)+1) = (((n+1):ℕ):ℝ)+1 by push_cast; ring,
      Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_one]
    simp [Nat.factorial_succ, hn, hf]
  · rcases not_and_or.mp h with hz | hz
    · simp [h, betaPDF_eq_zero_of_nonpos (le_of_not_gt hz)]
    · simp [h, betaPDF_eq_zero_of_one_le (le_of_not_gt hz)]

instance betaProbability (n : ℕ) : IsProbabilityMeasure (betaFraction n) := by
  rw [betaFraction_eq]
  exact isProbabilityMeasureBeta one_pos (by positivity)

instance phaseProbability : IsProbabilityMeasure phase where
  measure_univ := by
    rw [phase, withDensity_const, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    have h : (1 / (2*π)) * (π- -π) = 1 := by field_simp; ring
    rw [h, ENNReal.ofReal_one]

instance gaussProbability : IsProbabilityMeasure gauss := by
  rw [← gaussian_radius_phase]
  apply (Measure.isProbabilityMeasure_map_iff (show AEMeasurable fromRadiusPhase _ by unfold fromRadiusPhase cis; fun_prop)).mpr
  infer_instance

end QECC.ColumnLaw
