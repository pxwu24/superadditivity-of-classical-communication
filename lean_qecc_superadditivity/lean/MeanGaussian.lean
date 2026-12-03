module
public import Gaussian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
@[expose] public section

namespace QECMean
open Real MeasureTheory MeasureTheory.Measure Matrix Finset WithLp
open scoped Matrix InnerProductSpace ENNReal
noncomputable section
variable (I : Type*) [Fintype I]
local notation "V" => EuclideanSpace ℂ I

/-- Cartesian product Lebesgue measure transferred to the Euclidean norm. -/
def cartesianVolume : Measure V :=
  (volume : Measure (I → ℂ)).map (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ ℂ)).symm

theorem lift_cartesian : MeasurePreserving (toLp 2 : (I → ℂ) → V) volume (cartesianVolume I) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ ℂ)).symm.continuous.measurable.measurePreserving _

instance : (cartesianVolume I).IsAddHaarMeasure := by
  unfold cartesianVolume; infer_instance

theorem rotate_cartesian (U : V ≃ₗᵢ[ℂ] V) : MeasurePreserving U (cartesianVolume I) (cartesianVolume I) := by
  let T : V ≃ₗᵢ[ℝ] V := { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
  have h := T.measurePreserving
  refine ⟨U.continuous.measurable, ?_⟩
  rw [isAddLeftInvariant_eq_smul (cartesianVolume I) volume,
    Measure.map_smul _ U.continuous.measurable.aemeasurable]
  exact congrArg (_ • ·) h.map_eq

def gaussWeight (x : V) : ℝ := π⁻¹^Fintype.card I * exp (-‖x‖^2)
def standardLaw : Measure V := (cartesianVolume I).withDensity fun x ↦ ENNReal.ofReal (gaussWeight I x)

private theorem weight_cont : Continuous (gaussWeight I) := by unfold gaussWeight; fun_prop
private theorem weight_nonneg (x : V) : 0 ≤ gaussWeight I x := by unfold gaussWeight; positivity

theorem weight_coordinates (z : I → ℂ) : gaussWeight I (toLp 2 z) =
    ∏ i, (π⁻¹ * exp (-‖z i‖^2)) := by
  simp [gaussWeight, EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib,
    Real.exp_sum, Finset.prod_mul_distrib]

theorem standard_integral (f : V → ℝ) :
    (∫ x, f x ∂standardLaw I) =
    ∫ z : I → ℂ, f (toLp 2 z) * ∏ i, (π⁻¹ * exp (-‖z i‖^2)) := by
  rw [standardLaw, integral_withDensity_eq_integral_toReal_smul
    ((weight_cont I).measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (weight_nonneg I _), smul_eq_mul]
  rw [← (lift_cartesian I).integral_comp (MeasurableEquiv.toLp 2 (I → ℂ)).measurableEmbedding]
  simp only [weight_coordinates, mul_comm]

instance : IsProbabilityMeasure (standardLaw I) := by
  have norm : (∫ z : I → ℂ, ∏ i, (π⁻¹ * exp (-‖z i‖^2))) = 1 := by
    simpa using QECGaussian.diagonal_mgf (fun _ : I ↦ 0) 0 (fun _ ↦ by norm_num)
  have hh := standard_integral I (fun _ ↦ 1)
  simp only [one_mul, norm, integral_const, smul_eq_mul, mul_one] at hh
  refine ⟨?_⟩
  have ht : standardLaw I Set.univ ≠ ⊤ := by
    intro ht; simp [Measure.real, ht] at hh
  rw [← ENNReal.ofReal_toReal ht, show (standardLaw I Set.univ).toReal = 1 from hh]; simp

theorem rotation_integral (U : V ≃ₗᵢ[ℂ] V) (f : V → ℝ) :
    (∫ x, f (U x) ∂standardLaw I) = ∫ x, f x ∂standardLaw I := by
  have eq (x : V) : gaussWeight I (U x) = gaussWeight I x := by simp [gaussWeight]
  simp only [standardLaw, integral_withDensity_eq_integral_toReal_smul
    ((weight_cont I).measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (weight_nonneg I _), smul_eq_mul]
  simpa only [eq] using (rotate_cartesian I U).integral_comp U.toHomeomorph.measurableEmbedding
    (fun y ↦ gaussWeight I y * f y)

variable {I}
def quadratic (W : Matrix I I ℂ) [DecidableEq I] (x : V) : ℝ :=
  (inner ℂ x (Matrix.toEuclideanLin W x)).re

theorem diagonalize [DecidableEq I] {W : Matrix I I ℂ} (hW : W.IsHermitian) (x : V) :
    quadratic W x = ∑ i, hW.eigenvalues i * ‖hW.eigenvectorBasis.repr x i‖^2 := by
  let B := hW.eigenvectorBasis
  have ev (i : I) : Matrix.toEuclideanLin W (B i) = (hW.eigenvalues i : ℂ) • B i := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply, B, Complex.real_smul] using hW.mulVec_eigenvectorBasis i
  have ht : Matrix.toEuclideanLin W x = ∑ i, B.repr x i • ((hW.eigenvalues i : ℂ) • B i) := by
    conv_lhs => arg 2; rw [← B.sum_repr x]
    simp [_root_.map_sum, ev]
  rw [quadratic, ht, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (B i), ← B.repr_apply_apply]
  change (B.repr x i * ((hW.eigenvalues i : ℂ) * star (B.repr x i))).re = _
  rw [mul_left_comm, mul_comm (B.repr x i) (star (B.repr x i))]
  change ((hW.eigenvalues i : ℂ) * ((starRingEnd ℂ) (B.repr x i) * (B.repr x i))).re = _
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem gaussian_quadratic_mgf [DecidableEq I] {W : Matrix I I ℂ} (hW : W.IsHermitian)
    (s : ℝ) (hs : ∀ i, s * hW.eigenvalues i < 1) :
    (∫ x, exp (s * quadratic W x) ∂standardLaw I) = ∏ i, (1-s*hW.eigenvalues i)⁻¹ := by
  simp_rw [diagonalize hW]
  rw [rotation_integral I hW.eigenvectorBasis.repr (fun y ↦ exp (s * ∑ i, hW.eigenvalues i * ‖y i‖^2)),
    standard_integral]
  exact QECGaussian.diagonal_mgf _ _ hs

#print axioms gaussian_quadratic_mgf
end
end QECMean
