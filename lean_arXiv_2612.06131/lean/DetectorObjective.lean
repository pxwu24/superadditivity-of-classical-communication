import DetectorSpace
import ConstructionProbability
import Mathlib.Analysis.Convex.Integral

open Matrix Finset Metric Set MeasureTheory WithLp
open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QECDetector
variable {α κ D : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype D] [DecidableEq D]

def theta (m : ℕ) : ℝ := 64/9 * ((m:ℝ)-1)
def testPoly (m : ℕ) (u : ℝ) : ℝ := QECBudget.evenSum (16*m) (theta m * u)

theorem testPoly_pos (m : ℕ) (u : ℝ) : 0 < testPoly m u := by
  unfold testPoly QECBudget.evenSum
  rw [Finset.sum_range_succ']
  have hn : 0 ≤ ∑ k ∈ range (16*m), (theta m*u)^(2*(k+1))/((2*(k+1)).factorial:ℝ) :=
    sum_nonneg fun i _ => div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity)
  simpa only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
    add_pos_of_nonneg_of_pos hn (by norm_num : (0:ℝ) < 1)

theorem testPoly_even (m : ℕ) (u : ℝ) : testPoly m (-u) = testPoly m u := by
  simp [testPoly, QECBudget.evenSum, Even.neg_pow (even_two_mul _)]

def rayleigh (A : Matrix D D ℂ) (x : EuclideanSpace ℂ D) : ℝ :=
  (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)).re

def testMatrix (Q : α → κ → unitary (Matrix D D ℂ)) (w : WeightSpace κ) : Matrix D D ℂ :=
  QECReal.weighted (QECReal.relativeAverage Q) (matrixOf w)

def traceEnergy (Q : α → κ → unitary (Matrix D D ℂ)) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ‖(QECReal.relativeAverage Q i j).trace‖^2

def angularMoment (Q : α → κ → unitary (Matrix D D ℂ)) : ℝ :=
  ∫ w : sphere (0 : WeightSpace κ) 1,
    (∫ x : sphere (0 : EuclideanSpace ℂ D) 1,
      testPoly (Fintype.card D) (rayleigh (testMatrix Q w.val) x.val)
      ∂sphereLaw (EuclideanSpace ℂ D)) ∂sphereLaw (WeightSpace κ)

def objective (Q : α → κ → unitary (Matrix D D ℂ)) : ℝ :=
  let m := Fintype.card D
  let k := Fintype.card κ
  1000 * (3:ℝ)^(m-1) * 1001^(k^2) / testPoly m 0.287 * angularMoment Q +
    10^6/(m:ℝ)^2 * traceEnergy Q

theorem angularMoment_nonneg (Q : α → κ → unitary (Matrix D D ℂ)) : 0 ≤ angularMoment Q :=
  integral_nonneg fun w => integral_nonneg fun x => (testPoly_pos _ _).le

theorem traceEnergy_nonneg (Q : α → κ → unitary (Matrix D D ℂ)) : 0 ≤ traceEnergy Q :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

theorem objective_nonneg (Q : α → κ → unitary (Matrix D D ℂ)) : 0 ≤ objective Q := by
  unfold objective
  exact add_nonneg (mul_nonneg (div_nonneg (by positivity) (testPoly_pos _ _).le) (angularMoment_nonneg Q))
    (mul_nonneg (by positivity) (traceEnergy_nonneg Q))

end QECDetector
