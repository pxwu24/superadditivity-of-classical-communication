import DetectorSpace
import ConstructionAngular
import ConstructionGaussianCap
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

open Set MeasureTheory Measure Metric WithLp
open scoped ENNReal Real Pointwise BigOperators
noncomputable section
namespace QECDetector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The normalized angular law is independent of the choice of additive Haar measure. -/
theorem sphereLaw_from (μ : Measure E) [μ.IsAddHaarMeasure] :
    sphereLaw E = (μ.toSphere univ)⁻¹ • μ.toSphere := by
  let ν := ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E)
  let c := addHaarScalarFactor μ ν
  have hp : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  have hg : μ = (c : ℝ≥0∞) • ν := isAddLeftInvariant_eq_smul _ _
  have ha : μ.toSphere = (c : ℝ≥0∞) • ν.toSphere := by
    ext s hs
    rw [Measure.smul_apply, Measure.toSphere_apply' μ hs, Measure.toSphere_apply' ν hs, hg,
      Measure.smul_apply]
    change _ * ((c:ℝ≥0∞) * _) = c * (_ * _)
    ac_rfl
  unfold sphereLaw
  change (ν.toSphere univ)⁻¹ • ν.toSphere = _
  rw [ha, Measure.smul_apply, smul_smul]
  change _ = (((c:ℝ≥0∞) * ν.toSphere univ)⁻¹ * c) • ν.toSphere
  rw [ENNReal.mul_inv (Or.inl (by simp [hp])) (Or.inl ENNReal.coe_ne_top)]
  congr 1
  rw [mul_right_comm, ENNReal.inv_mul_cancel (by simp [hp]) ENNReal.coe_ne_top, one_mul]

/-- Integral of any directional statistic under a normalized radial density.
Working with a full ambient integral makes changes to Cartesian coordinates
available without choosing a point of the sphere at the origin. -/
theorem normalized_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : sphere (0:E) 1 → ℝ) (g : ℝ → ℝ)
    (hprob : (∫ x : E, g ‖x‖ ∂μ) = 1) :
    (∫ x : ({(0:E)}ᶜ : Set E), f ((homeomorphUnitSphereProd E x).1) * g ‖x.val‖ ∂μ.comap (↑)) =
      ∫ u, f u ∂sphereLaw E := by
  rw [sphereLaw_from μ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← div_eq_inv_mul]
  have hh : (∫ x : ({(0:E)}ᶜ : Set E), g ‖x.val‖ ∂μ.comap (↑)) = 1 := by
    rwa [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E => g ‖x‖),
      restrict_compl_singleton]
  simpa only [homeomorphUnitSphereProd_apply_snd_coe, Measure.real] using
    QECC.Construction.radial_density_angle μ f (fun r => g r.val)
      (by simpa only [homeomorphUnitSphereProd_apply_snd_coe] using hh)

end QECDetector
