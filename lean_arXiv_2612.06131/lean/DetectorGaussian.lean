import DetectorPolar
import MeanGaussian

open Set MeasureTheory Measure Metric WithLp Finset Real
open scoped ENNReal Real Pointwise BigOperators InnerProductSpace
noncomputable section
namespace QECDetector
variable {D : Type*} [Fintype D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D

def directionalLift (f : sphere (0:V) 1 → ℝ) (x : V) : ℝ :=
  if h : x = 0 then 0 else f ((homeomorphUnitSphereProd V ⟨x,h⟩).1)

theorem gaussian_direction (f : sphere (0:V) 1 → ℝ) :
    (∫ z, directionalLift f z ∂QECMean.standardLaw D) = ∫ u, f u ∂sphereLaw V := by
  let μ := QECMean.cartesianVolume D
  let g := fun r : ℝ => π⁻¹^Fintype.card D * exp (-r^2)
  have hd (F : V → ℝ) : (∫ z, F z ∂QECMean.standardLaw D) =
      ∫ z, F z * g ‖z‖ ∂μ := by
    rw [QECMean.standardLaw, integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x : V => ENNReal.ofReal (QECMean.gaussWeight D x)) by
        unfold QECMean.gaussWeight; fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    have hn (z : V) : 0 ≤ QECMean.gaussWeight D z := by unfold QECMean.gaussWeight; positivity
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have hp := hd (fun _ => 1)
  simp at hp
  rw [hd]
  calc _ = ∫ z : ({(0:V)}ᶜ : Set V), f ((homeomorphUnitSphereProd V z).1) * g ‖z.val‖ ∂μ.comap (↑) := by
            have zz := integral_subtype_comap (μ := μ) (measurableSet_singleton (0:V)).compl
              (fun z : V => directionalLift f z * g ‖z‖)
            rw [restrict_compl_singleton] at zz
            rw [← zz]
            apply integral_congr_ae
            filter_upwards with z
            have h : z.val ≠ 0 := z.property
            simp only [directionalLift, dif_neg h]
       _ = _ := normalized_radial μ f g hp.symm

/-- Change the orthonormal coordinate basis used for the Gaussian direction. -/
theorem gaussian_angular_coordinates (U : V ≃ₗᵢ[ℂ] V) (f : sphere (0:V) 1 → ℝ) :
    (∫ z : D → ℂ, directionalLift f (U (toLp 2 z)) *
      ∏ i, (π⁻¹ * exp (-‖z i‖^2))) = ∫ u, f u ∂sphereLaw V := by
  rw [← QECMean.standard_integral D (fun v => directionalLift f (U v)),
    QECMean.rotation_integral D U (directionalLift f), gaussian_direction]

def onSphere (U : V ≃ₗᵢ[ℂ] V) (v : sphere (0:V) 1) : sphere (0:V) 1 :=
  ⟨U v.val, by simp⟩

theorem sphere_rotation (U : V ≃ₗᵢ[ℂ] V) (f : sphere (0:V) 1 → ℝ) :
    (∫ u, f (onSphere U u) ∂sphereLaw V) = ∫ u, f u ∂sphereLaw V := by
  rw [← gaussian_direction (fun u => f (onSphere U u)), ← gaussian_direction f,
    ← QECMean.rotation_integral D U (directionalLift f)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x=0
  · subst x; simp [directionalLift]
  have hu : U x ≠ 0 := by simpa using hx
  simp only [directionalLift, dif_neg hx, dif_neg hu]
  apply congrArg f
  apply Subtype.ext
  change U (homeomorphUnitSphereProd V ⟨x,hx⟩).1.val =
    (homeomorphUnitSphereProd V ⟨U x,hu⟩).1.val
  simp [homeomorphUnitSphereProd_apply_fst_coe, ← Complex.coe_smul]

end QECDetector
