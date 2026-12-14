import OperationalDimension
import QIT.Core.POVMProbability

namespace QECC.Operational
open QIT Matrix
open scoped ComplexOrder MatrixOrder NNReal
noncomputable section
variable {b M : Type*} [Fintype b] [DecidableEq b] [Fintype M] [DecidableEq M]

theorem message_count (X : M → State b) (P : POVM M b)
    (err : ∀ i,1-(P.prob (X i) i : ℝ) ≤ 1/2) :
    (Fintype.card M:ℝ) ≤ 2*Fintype.card b := by
  apply half_success_count (fun i => (X i).matrix) P.effects (fun i => (X i).pos)
    (fun i => (X i).trace_eq_one) P.pos P.sum_eq_one
  intro i
  have h := err i
  rw [QIT.POVM.prob_eq_trace_re] at h
  linarith
end
end QECC.Operational
