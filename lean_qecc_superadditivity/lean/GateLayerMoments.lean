import GateLayerCoordinate
import GateLayerTest
import GateLocalMeasures
import GateDigitDistribution
import GatePhysicalDistribution
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MeasureTheory QECC.ColumnLaw MvPolynomial Real Set
open Function (update)
open scoped QECMean

theorem packed_layer_moments (N n D : ℕ) (hn : n≤2*N+1) (hD : D<2*N+1) (budget : D/2+n<2*N+1)
    (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) (hp : p.totalDegree ≤ D) :
    (∫ t, packedTest p t ∂(Measure.pi (fun j : Fin n => rotationDigitLaw N (n-1-j.val)
      (by have := j.isLt; omega))).prod (Measure.pi fun _ : Fin (n+1) => planLaw (phasePlan N))) =
      ∫ t, packedTest p t ∂(Measure.pi (fun j : Fin n => rotationPhysicalLaw (n-1-j.val))).prod
        (Measure.pi fun _ : Fin (n+1) => phase) := by
  obtain ⟨B,hB⟩ := packedTest_bounded p
  apply replace_two_blocks _ _ _ _ _ (packedTest_meas p) hB
  · intro i r θ
    exact rotation_coordinate_exact N n (n-1-i.val) D _ p hp (by omega) r θ i (betaPlan_interval _ _ _)
  · intro i r θ
    exact phase_coordinate_exact N n p (hp.trans_lt hD) r θ i

#print axioms packed_layer_moments
end QECC.Construction
