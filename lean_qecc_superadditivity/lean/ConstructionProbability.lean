module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

public section
namespace QECC.Construction
open MeasureTheory Set

/-- The Rayleigh quotient on the orthogonal complement exceeds the second
threshold on more than 1/1000 of the sphere, given the trace and norm estimates
of the paper. This argument applies to any probability space. -/
theorem orthogonal_good_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) {C : ℝ}
    (hC : 0 < C) (hmeas : Measurable Y) (hi : Integrable Y μ)
    (hbound : ∀ ω, Y ω ≤ C) (hmean : -0.003*C < ∫ ω, Y ω ∂μ) :
    (1:ℝ)/1000 < μ.real {ω | -0.005*C < Y ω} := by
  let E := {ω | -0.005*C < Y ω}
  have hm : MeasurableSet E := measurableSet_lt measurable_const hmeas
  let boost := E.indicator (fun _ ↦ 1.005*C)
  have ib : Integrable boost μ := (integrable_const _).indicator hm
  have major (ω : Ω) : Y ω ≤ -0.005*C + boost ω := by
    by_cases h : ω ∈ E
    · simp only [boost, Set.indicator_of_mem h]
      linarith [hbound ω]
    · have h' : Y ω ≤ -0.005*C := le_of_not_gt h
      simpa [boost, h] using h'
  have hmajor := integral_mono hi ((integrable_const _).add ib) major
  change (∫ ω, Y ω ∂μ) ≤ ∫ ω, (-0.005*C + boost ω) ∂μ at hmajor
  rw [integral_add (integrable_const _) ib, integral_const] at hmajor
  simp only [boost, integral_indicator_const _ hm, smul_eq_mul, probReal_univ, one_mul] at hmajor
  by_contra! hbad
  have hx := mul_le_mul_of_nonneg_right hbad hC.le
  change μ.real E * C ≤ _ at hx
  nlinarith

/-- The trace estimate implies the numerical lower bound on the mean over the
orthogonal complement for the actual data dimension. -/
theorem orthogonal_trace_lower {C trace eigen : ℝ} (hc : 0.433 < C)
    (ht : -(2^44:ℝ)/1000 ≤ trace) (he : eigen ≤ C) :
    -0.003*C < (trace-eigen)/((2:ℝ)^44-1) := by
  apply (lt_div_iff₀ (by norm_num)).2
  norm_num at *
  linarith

/-- Lower bound the expectation by the probability of a test region times a
pointwise lower bound there. -/
theorem mean_lower_on_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → ℝ) (E : Set Ω)
    (hmeas : MeasurableSet E) (hi : Integrable H μ) (hnon : ∀ ω, 0 ≤ H ω)
    (a : ℝ) (hE : ∀ ω ∈ E, a ≤ H ω) :
    μ.real E * a ≤ ∫ ω, H ω ∂μ := by
  have hminor (ω : Ω) : E.indicator (fun _ ↦ a) ω ≤ H ω := by
    by_cases h : ω ∈ E
    · simpa [h] using hE ω h
    · simpa [h] using hnon ω
  simpa only [integral_indicator_const _ hmeas, smul_eq_mul] using
    integral_mono ((integrable_const a).indicator hmeas) hi hminor

/-- Markov's step for the random-error remark, with the printed error rate. -/
theorem probability_good_defect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H C : Ω → ℝ) (hC : Measurable C)
    (hi : Integrable H μ) (hnon : ∀ ω, 0 ≤ H ω)
    (detector : ∀ ω, 0.433 < C ω → 1 ≤ H ω)
    (hmean : (∫ ω, H ω ∂μ) < 2/10^12) :
    1-2/(10:ℝ)^12 < μ.real {ω | C ω ≤ 0.433} := by
  let bad := {ω | 0.433 < C ω}
  have hm : MeasurableSet bad := measurableSet_lt measurable_const hC
  have hbound := mean_lower_on_event μ H bad hm hi hnon 1 detector
  have he : {ω | C ω ≤ 0.433} = badᶜ := by ext ω; simp [bad]
  rw [he, measureReal_compl hm, probReal_univ]
  linarith

end QECC.Construction
