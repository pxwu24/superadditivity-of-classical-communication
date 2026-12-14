import OperationalEntropyState
import QIT.Information.Entropy.Entropy

noncomputable section
namespace QECOperational
open QECShor.BlockEnsembles
variable {A : Type} [Fintype A] [DecidableEq A]

/-- QuAIR HSW uses bits. The finite-ensemble information in this manuscript
uses nats, on exactly the same density matrix. -/
theorem entropy_units (x : QIT.State A) :
    QIT.State.vonNeumann x * Real.log 2 = entropy (stateEquiv.symm x) := by
  exact spectral_bits_to_nats x

#print axioms entropy_units
end QECOperational
