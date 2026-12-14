module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

public section
namespace QECC.Construction
open Set Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- A radial density splits into the uniform angular measure and a radial
factor. The domain omits the origin exactly as in the standard polar-coordinate
homeomorphism. The first coordinate is the normalized direction. -/
theorem angular_radial_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : sphere (0:E) 1 → ℝ) (g : Ioi (0:ℝ) → ℝ) :
    (∫ x : ({(0:E)}ᶜ : Set E), f ((homeomorphUnitSphereProd E x).1) *
      g ((homeomorphUnitSphereProd E x).2) ∂μ.comap (↑)) =
    (∫ u, f u ∂μ.toSphere) * ∫ r, g r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  rw [← integral_prod_mul]
  exact μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (fun y ↦ f y.1 * g y.2)

/-- The directional expectation under any normalized radial density equals
the normalized spherical expectation. -/
theorem radial_density_angle (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : sphere (0:E) 1 → ℝ) (g : Ioi (0:ℝ) → ℝ)
    (hprob : (∫ x : ({(0:E)}ᶜ : Set E),
        g ((homeomorphUnitSphereProd E x).2) ∂μ.comap (↑)) = 1) :
    (∫ x : ({(0:E)}ᶜ : Set E), f ((homeomorphUnitSphereProd E x).1) *
        g ((homeomorphUnitSphereProd E x).2) ∂μ.comap (↑)) =
      (∫ u, f u ∂μ.toSphere) / μ.toSphere.real univ := by
  have norm := angular_radial_integral μ (fun _ ↦ (1:ℝ)) g
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, hprob] at norm
  have hm : μ.toSphere.real univ ≠ 0 := by
    intro hz
    simp [hz] at norm
  rw [angular_radial_integral, eq_div_iff hm]
  calc _ = (∫ u, f u ∂μ.toSphere) * (μ.toSphere.real univ *
             ∫ r, g r ∂Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by ring
       _ = _ := by rw [← norm, mul_one]

end QECC.Construction
