module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import ConstructionSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public section

namespace QECGaussian
open Real MeasureTheory Finset
open scoped BigOperators

/-- The standard complex Gaussian density is π⁻¹ exp(-‖z‖²). -/
theorem single_coordinate {s : ℝ} (hs : s < 1) :
    (∫ z : ℂ, Real.exp (s*‖z‖^2) * (Real.pi⁻¹ * Real.exp (-‖z‖^2))) = (1-s)⁻¹ := by
  have hf (z : ℂ) : exp (s*‖z‖^2) * (π⁻¹ * exp (-‖z‖^2)) =
      π⁻¹ * exp (-(1-s)*‖z‖^2) := by
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  simp_rw [hf, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) (sub_pos.mpr hs), Complex.finrank_real_complex]
  norm_num
  field_simp [Real.pi_ne_zero]

/-- Quadratic-form moment in eigen-coordinates. The integral uses the density
of a vector of independent standard complex Gaussians, including its normalizer. -/
theorem diagonal_mgf {ι : Type*} [Fintype ι] (e : ι → ℝ) (t : ℝ)
    (h : ∀ j, t*e j < 1) :
    (∫ z : ι → ℂ, Real.exp (t * ∑ j, e j * ‖z j‖^2) *
        ∏ j, (Real.pi⁻¹ * Real.exp (-‖z j‖^2))) =
      ∏ j, (1-t*e j)⁻¹ := by
  have eqf (z : ι → ℂ) : exp (t * ∑ j, e j * ‖z j‖^2) *
        ∏ j, (π⁻¹ * exp (-‖z j‖^2)) =
      ∏ j, (exp (t*e j*‖z j‖^2) * (π⁻¹ * exp (-‖z j‖^2))) := by
    simp only [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [eqf]
  rw [integral_fintype_prod_volume_eq_prod (fun j (z : ℂ) =>
      exp (t*e j*‖z‖^2) * (π⁻¹ * exp (-‖z‖^2)))]
  exact prod_congr rfl (fun j _ => single_coordinate (h j))

/-- Combining the Gaussian integral and the traceless spectral bound gives
the published exponential upper bound for a diagonalized complex quadratic form. -/
theorem diagonal_mgf_bound {ι : Type*} [Fintype ι] (e : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (htr : ∑ i, e i = 0) (hsq : ∑ i, (e i)^2 ≤ 1) :
    (∫ z : ι → ℂ, Real.exp (t * ∑ j, e j * ‖z j‖^2) *
        ∏ j, (Real.pi⁻¹ * Real.exp (-‖z j‖^2))) ≤ exp (-log (1-t)-t) := by
  have hpos (i : ι) : t*e i < 1 := by
    have h := (Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (mem_univ i)).trans hsq
    have hi : e i ≤ 1 := by nlinarith [sq_nonneg (e i-1)]
    exact (mul_le_of_le_one_right ht hi).trans_lt ht1
  rw [diagonal_mgf e t hpos]
  have h := QECC.Construction.traceless_logdet_bound e ht ht1 htr hsq
  have he := exp_le_exp.mpr h
  simpa [Real.exp_sum, Real.exp_neg, fun i => exp_log (sub_pos.mpr (hpos i))] using he

#print axioms diagonal_mgf_bound
end QECGaussian
