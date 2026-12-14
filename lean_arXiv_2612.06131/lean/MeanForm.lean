module
public import MeanGaussian


public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Finset Matrix WithLp Real
open scoped Matrix InnerProductSpace
noncomputable section
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)

def rowForm (W : Matrix I I ℂ) (Y : I → V) : ℝ :=
  ∑ i, ∑ j, (W i j * inner ℂ (Y i) (Y j)).re

theorem rowForm_coordinates (W : Matrix I I ℂ) (Y : I → V) :
    rowForm W Y = ∑ d, quadratic W (toLp 2 (fun i ↦ Y i d)) := by
  unfold rowForm quadratic
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, ofLp_toLp,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1; ring

end
end QECMean
