import FiveQubit.FinalLift
import FiveQubit.FinalGeneralSDP

/-! The affine change of objective between the minimization and the
maximization used to certify the five-copy bound. -/

open Matrix FiveQubit.Tensor
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Final
set_option maxRecDepth 2500

/-- The entropy minorant on the fifth symmetric power. -/
def lowerOperator : Matrix H5 H5 ℂ :=
  (Real.log 6 + 3.075) • (1 : Matrix H5 H5 ℂ) - Final.momentOperator W5

theorem lower_objective (X : State H5) :
    (lowerOperator * X.mat).trace.re =
      Real.log 6 + 3.075 - (Final.momentOperator W5 * X.mat).trace.re := by
  rw [lowerOperator, sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    X.tr_one, Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]

theorem lower_certificate :
    GeneralSDP.Certificate (splitCompressed W5 W4) lowerOperator (Real.log 6 + 0.805289)
      ↔ Final.DualInequality := by
  have h : lowerOperator - (Real.log 6 + 0.805289) • (1 : Matrix H5 H5 ℂ) =
      (2.269711 : ℝ) • (1 : Matrix H5 H5 ℂ) - Final.momentOperator W5 := by
    rw [lowerOperator, sub_right_comm, ← sub_smul,
      show Real.log 6 + 3.075 - (Real.log 6 + 0.805289) = 2.269711 by ring]
  simp only [GeneralSDP.Certificate, Final.DualInequality, h, sub_sub]

/-- Relating optimal values uses only the given minimizer and its optimality. -/
theorem lower_value (v : ℝ) (hv : GeneralSDP.IsValue (splitCompressed W5 W4) lowerOperator v) :
    IsGreatest {z : ℝ | ∃ X : State H5, GeneralSDP.Feasible (splitCompressed W5 W4) X ∧
      z = (Final.momentOperator W5 * X.mat).trace.re} (Real.log 6 + 3.075 - v) := by
  obtain ⟨⟨X,hx,he⟩,hall⟩ := hv
  constructor
  · refine ⟨X,hx,?_⟩
    rw [← he, lower_objective, sub_sub_cancel]
  · intro z hz
    change ∃ Y : State H5, GeneralSDP.Feasible (splitCompressed W5 W4) Y ∧
      z = (Final.momentOperator W5 * Y.mat).trace.re at hz
    obtain ⟨Y,hy,heq⟩ := hz
    rw [heq]
    have h := hall Y hy
    rw [lower_objective] at h
    linarith

end FiveQubit.Final

#print axioms FiveQubit.Final.lower_certificate
#print axioms FiveQubit.Final.lower_value
