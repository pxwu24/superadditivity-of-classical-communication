import ColumnLawBits
import ColumnLawLayer
import ListsPhysicalMoments
import GateLocalRules
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory Real QECC.Construction

theorem fairSign_integral (f : Bool → ℝ) :
    (∫ b, f b ∂fairSign) = (f false + f true)/2 := by
  rw [fairSign,PMF.integral_eq_sum]
  simp [Fintype.sum_bool,PMF.uniformOfFintype_apply,smul_eq_mul] <;> ring

theorem fairSign_complex (f : Bool → ℂ) :
    (∫ b, f b ∂fairSign) = (f false + f true)/2 := by
  rw [fairSign,PMF.integral_eq_sum]
  simp [Fintype.sum_bool,PMF.uniformOfFintype_apply,Complex.real_smul] <;> ring

theorem physical_fourSigns (f : ℝ → ℝ → ℂ) (z : ℝ) :
    (∫ e, ∫ d, f (signR e * √z) (signR d * √(1-z)) ∂fairSign ∂fairSign) = fourSigns f z := by
  simp_rw [fairSign_complex]
  simp [fourSigns,signR] <;> ring

theorem signed_coordinates_moment (a b : ℕ) (z : ℝ) :
    (∫ e, ∫ d, (signR e * √z)^a * (signR d * √(1-z))^b ∂fairSign ∂fairSign) = signMoment a b z := by
  simp_rw [fairSign_integral]
  simp [signMoment,signR] <;> ring

/-- The signed beta-coordinate expectation entering the physical
recursive sampler, with both random signs explicitly integrated. -/
theorem physical_signed_rotation_moment {N M : ℕ} (hM : M=2*N+1) (n a b D : ℕ)
    (hd : a+b≤D) (hb : D/2+n<M) :
    (∫ z, ∫ e, ∫ d, (signR e * √z)^a * (signR d * √(1-z))^b ∂fairSign ∂fairSign ∂betaFraction n)
      = rotationNodeMoment N M n a b := by
  simp_rw [signed_coordinates_moment]
  exact physical_rotation_moment hM n a b D hd hb

end QECC.ColumnLaw
