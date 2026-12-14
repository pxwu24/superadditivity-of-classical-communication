module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
namespace QECC.Construction
open MeasureTheory Set Filter Real
open scoped Topology BigOperators

private theorem radial_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in Ioi a, r * exp (-r^2)) = exp (-a^2)/2 := by
  let F (r : ℝ) := - exp (-r^2)/2
  have der (r : ℝ) : HasDerivAt F (r * exp (-r^2)) r := by
    have h := ((((hasDerivAt_id r).pow 2).neg.exp).neg).div_const 2
    change HasDerivAt F _ r at h
    convert h using 1
    simp
    ring
  have ht : Tendsto (fun r : ℝ ↦ exp (-r^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlim : Tendsto F atTop (𝓝 0) := by simpa [F] using ht.neg.div_const 2
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := a) (fun r _ ↦ der r) (fun r hr ↦ mul_nonneg (ha.trans hr.le) (exp_pos _).le) hlim
  dsimp [F] at h
  linarith

/-- The exact Rayleigh tail of one standard complex Gaussian coordinate,
computed directly with planar Lebesgue measure. -/
theorem complex_gaussian_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫ z : ℂ, if a < ‖z‖ then π⁻¹ * exp (-‖z‖^2) else 0) = exp (-a^2) := by
  let f (r : ℝ) := if a < r then π⁻¹ * exp (-r^2) else 0
  change (∫ z : ℂ, f ‖z‖) = _
  rw [integral_fun_norm_addHaar volume f, Complex.finrank_real_complex]
  have hvol : volume.real (Metric.ball (0:ℂ) 1) = π := by
    simp [measureReal_def, NNReal.coe_real_pi]
  rw [hvol]
  have hfun (r : ℝ) : r^(2-1 : ℕ) • f r =
      (Ioi a).indicator (fun r : ℝ ↦ π⁻¹ * (r * exp (-r^2))) r := by
    by_cases h : a < r <;> simp [f, Set.indicator, h] <;> ring
  simp_rw [hfun]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha),
    integral_const_mul, radial_tail ha]
  simp [nsmul_eq_mul, smul_eq_mul, Real.pi_ne_zero]
  <;> ring

/-- For independent standard complex Gaussians, condition on all orthogonal
coordinates and enforce |z₀|² > 2∑|zⱼ|². The resulting probability is
3^(-d), the cap probability for squared projection greater than 2/3 after
normalizing the vector. -/
theorem gaussian_projection_cap {ι : Type*} [Fintype ι] :
    (∫ y : ι → ℂ, (∫ z : ℂ, if √(2 * ∑ i, ‖y i‖^2) < ‖z‖ then
        π⁻¹ * exp (-‖z‖^2) else 0) * ∏ i, (π⁻¹ * exp (-‖y i‖^2))) =
      ((3:ℝ)⁻¹)^Fintype.card ι := by
  have hp (y : ι → ℂ) : 0 ≤ 2*∑ i, ‖y i‖^2 := by positivity
  simp_rw [complex_gaussian_tail (Real.sqrt_nonneg _), Real.sq_sqrt (hp _)]
  have h := QECGaussian.diagonal_mgf (ι := ι) (fun _ ↦ 1) (-2) (fun _ ↦ by norm_num)
  norm_num [neg_mul] at h ⊢
  simpa only [one_div, inv_pow] using h

end QECC.Construction
