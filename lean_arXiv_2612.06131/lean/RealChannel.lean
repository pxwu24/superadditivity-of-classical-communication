import RealAdapter
import RealExample

open Matrix Finset QECVerification QECC.Construction QECPaper QECNumbers
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal

abbrev ArrayQ := Mask → ErrorIndex → unitary (Matrix HalfData HalfData ℂ)

theorem physicalFlip_real (a : Mask) :
    (physicalFlip a).map (starRingEnd ℂ) = physicalFlip a := by
  ext p q
  simp [physicalFlip, flipMatrix, Matrix.map_apply, Matrix.submatrix_apply, apply_ite]

/-- The minimum-output entropy gap for the paper's actual five-check encoder,
real orthogonal errors and tensor square. The sole bound assumes the supremum
of the weighted averages of the 32 relative unitaries is at most 433/1000. -/
theorem explicit_square_gap (Q : ArrayQ)
    (bound : sSup (Set.range (fun W : {W : Matrix ErrorIndex ErrorIndex ℂ // admissible W} =>
      ‖weighted (relativeAverage Q) W.val‖)) ≤ 0.433) :
    gapBound ≤ circuitGap Q physicalFlip physicalFlip_isometry ∧
      4/10^8 < circuitGap Q physicalFlip physicalFlip_isometry := by
  apply circuit_gap_bound Q physicalFlip physicalFlip_isometry physicalFlip_square physicalFlip_real _ _ bound
  · simp [nReg, Mask, HalfData, Fintype.card_pi]
  · simp [dReg, HalfData]

#print axioms explicit_square_gap
end QECReal
