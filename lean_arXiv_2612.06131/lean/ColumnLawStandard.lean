module
public import ColumnLawProbability
public import MeanGaussian
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory Real WithLp Finset
open scoped ENNReal

private def gw (z : ℂ) := π⁻¹ * exp (-‖z‖^2)
private theorem scalar_box {s : Set ℂ} (hs : MeasurableSet s) : (gauss s).toReal = ∫ z, s.indicator gw z := by
  have hi : ∫ z, s.indicator (fun _ : ℂ ↦ (1:ℝ)) z ∂gauss = (gauss s).toReal := by
    rw [integral_indicator hs]; simp [measureReal_def]
  rw [← hi, gauss, integral_withDensity_eq_integral_toReal_smul
    (show Measurable gaussDensity by unfold gaussDensity; fun_prop)
    (Filter.Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
  by_cases hz : z ∈ s <;> simp [hz, gaussDensity,gw, smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π⁻¹ * exp (-‖z‖^2))]

/-- Coordinate form of the isotropic Gaussian measure used in the mean
estimate: its coordinates are precisely independent copies of gauss. -/
theorem standard_coordinates (I : Type*) [Fintype I] :
    MeasurePreserving (ofLp : EuclideanSpace ℂ I → (I → ℂ))
      (QECMean.standardLaw I) (Measure.pi fun _ : I ↦ gauss) := by
  classical
  let e := MeasurableEquiv.toLp 2 (I → ℂ)
  have he : Measurable (ofLp : EuclideanSpace ℂ I → (I → ℂ)) := e.symm.measurable
  refine ⟨he, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let S := univ.pi s
  have hS : MeasurableSet S := MeasurableSet.univ_pi hs
  rw [Measure.map_apply he hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (fun _ _ ↦ measure_ne_top _ _))).mp
  rw [ENNReal.toReal_prod]
  have box (z : I → ℂ) :
      S.indicator (fun _ ↦ (1:ℝ)) z * (∏ i, gw (z i)) = ∏ i, (s i).indicator gw (z i) := by
    by_cases h : z ∈ S
    · have h' : ∀ i, z i ∈ s i := mem_univ_pi.mp h
      simp [h,h']
    · obtain ⟨j,hj⟩ : ∃ j, z j ∉ s j := Classical.not_forall.mp (fun c ↦ h (mem_univ_pi.mpr c))
      simp only [Set.indicator_of_notMem h, zero_mul]
      symm
      exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
  have ind : (∫ x : EuclideanSpace ℂ I, S.indicator (fun _ ↦ (1:ℝ)) (ofLp x) ∂QECMean.standardLaw I)
      = (QECMean.standardLaw I ((@ofLp 2 (I → ℂ)) ⁻¹' S)).toReal := by
    change (∫ x : EuclideanSpace ℂ I, _ ∂_) = _
    simpa only [← Set.indicator_comp_right, Function.comp_def] using
      (show (∫ x, ((ofLp : EuclideanSpace ℂ I → (I → ℂ)) ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) x ∂QECMean.standardLaw I) = _ by
        rw [integral_indicator (he hS)]; simp [measureReal_def])
  rw [← ind, QECMean.standard_integral]
  change (∫ z : I → ℂ, S.indicator (fun _ ↦ (1:ℝ)) z * ∏ i, gw (z i)) = _
  simp_rw [box]
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (scalar_box (hs i)).symm

end QECC.ColumnLaw
