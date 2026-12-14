module
public import MeanGaussian
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Finset WithLp Real
open scoped ENNReal
noncomputable section

/-- One normalized standard complex Gaussian coordinate. -/
def coordinateLaw : Measure ℂ := (standardLaw Unit).map (fun x ↦ x ())
private theorem coord_meas {I : Type*} [Fintype I] (i : I) :
    Measurable (fun x : EuclideanSpace ℂ I ↦ x i) :=
  (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (I → ℂ)).symm.measurable

instance : IsProbabilityMeasure coordinateLaw := ⟨by
  rw [coordinateLaw, Measure.map_apply (coord_meas ()) MeasurableSet.univ]; simp⟩

theorem integral_coordinate (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂coordinateLaw) = ∫ z : ℂ, f z * (π⁻¹ * exp (-‖z‖^2)) := by
  rw [coordinateLaw, integral_map (coord_meas ()).aemeasurable hf.aestronglyMeasurable, standard_integral]
  simp only [Fintype.prod_unique]
  exact (volume_preserving_funUnique Unit ℂ).integral_comp (MeasurableEquiv.funUnique Unit ℂ).measurableEmbedding
    (fun z : ℂ ↦ f z * (π⁻¹ * exp (-‖z‖^2)))

theorem independent_coordinates (I : Type*) [Fintype I] :
    MeasurePreserving (@ofLp 2 (I → ℂ)) (standardLaw I) (Measure.pi fun _ : I ↦ coordinateLaw) := by
  let e := (MeasurableEquiv.toLp 2 (I → ℂ)).symm
  refine ⟨e.measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let F (i : I) := (s i).indicator (fun _ ↦ (1:ℝ))
  have hm (i) : Measurable (F i) := measurable_const.indicator (hs i)
  have rect (z : I → ℂ) : (Set.univ.pi s).indicator (fun _ ↦ (1:ℝ)) z = ∏ i, F i (z i) := by
    classical
    by_cases h : z ∈ Set.univ.pi s
    · simp [F, h, (Set.mem_univ_pi.mp h)]
    · obtain ⟨i,hi⟩ := not_forall.mp (fun h' ↦ h (Set.mem_univ_pi.mpr h'))
      rw [Set.indicator_of_notMem h, Finset.prod_eq_zero (mem_univ i) (by simp [F,hi])]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (by finiteness))).mp
  rw [ENNReal.toReal_prod, ← measureReal_def, ← integral_indicator_one (MeasurableSet.univ_pi hs)]
  change (∫ z, (Set.univ.pi s).indicator (fun _ ↦ (1:ℝ)) z ∂(standardLaw I).map e) = _
  rw [e.measurableEmbedding.integral_map, standard_integral]
  change (∫ z : I→ℂ, (Set.univ.pi s).indicator (fun _ ↦ (1:ℝ)) z * _) = _
  simp only [ofLp_toLp, rect, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i (z : ℂ) ↦ F i z * (π⁻¹ * exp (-‖z‖^2)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← integral_coordinate _ (hm i), integral_indicator_const _ (hs i)]
  simp [Measure.real]

#print axioms independent_coordinates
end
end QECMean
