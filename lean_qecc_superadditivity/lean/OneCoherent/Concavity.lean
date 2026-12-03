import QICLean.Analysis.KleinInequality
import QICLean.Algebra.MatrixAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite-ensemble concavity of the actual eigenvalue-defined von Neumann entropy.
This file introduces no assumptions or axioms.  It derives concavity from the
proved support version of Klein's inequality in QICLean.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace OneCoherent

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

def averageMatrix (w : ι → ℝ) (A : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, w i • A i

omit [Fintype n] [DecidableEq n] in
theorem averageMatrix_posSemidef (w : ι → ℝ) (A : ι → Matrix n n ℂ)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, (A i).PosSemidef) :
    (averageMatrix w A).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ => (hA i).smul (hw i)

omit [DecidableEq n] in
theorem averageMatrix_trace_one (w : ι → ℝ) (A : ι → Matrix n n ℂ)
    (hw1 : ∑ i, w i = 1) (htr : ∀ i, (A i).trace = 1) :
    (averageMatrix w A).trace = 1 := by
  simp only [averageMatrix, Matrix.trace_sum, Matrix.trace_smul, htr,
    Complex.real_smul, mul_one]
  exact_mod_cast hw1

theorem entropy_concave_fin (w : ι → ℝ) (A : ι → Matrix n n ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hA : ∀ i, (A i).PosSemidef) (htr : ∀ i, (A i).trace = 1) :
    (∑ i, w i * vonNeumannEntropy (A i) (hA i).isHermitian) ≤
      vonNeumannEntropy (averageMatrix w A)
        (averageMatrix_posSemidef w A hw hA).isHermitian := by
  let S := averageMatrix w A
  have hS : S.PosSemidef := averageMatrix_posSemidef w A hw hA
  have hStr : S.trace = 1 := averageMatrix_trace_one w A hw1 htr
  have hterm (i : ι) : 0 ≤ w i * quantumRelativeEntropy (A i) S := by
    by_cases hz : w i = 0
    · simp [hz]
    apply mul_nonneg (hw i)
    apply quantumRelativeEntropy_nonneg_general (hA i) (htr i) hS hStr
    intro v hv
    have hzero := Matrix.PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero
      (B := fun j => w j • A j) (fun j => (hA j).smul (hw j)) hv i
    rw [Matrix.smul_mulVec] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hz
  have hsum : 0 ≤ ∑ i, w i * quantumRelativeEntropy (A i) S :=
    Finset.sum_nonneg fun i _ => hterm i
  have hcross :
      (∑ i, w i * ((A i * CFC.log S).trace).re) =
        ((S * CFC.log S).trace).re := by
    simp only [S, averageMatrix, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log (hA _).isHermitian,
    mul_sub, mul_neg] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hcross] at hsum
  have hself := vonNeumannEntropy_eq_neg_trace_mul_log hS.isHermitian
  change (∑ i, w i * vonNeumannEntropy (A i) (hA i).isHermitian) ≤
    vonNeumannEntropy S hS.isHermitian
  linarith

end OneCoherent
