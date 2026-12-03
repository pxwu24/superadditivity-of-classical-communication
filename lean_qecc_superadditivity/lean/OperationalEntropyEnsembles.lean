import OperationalEntropy
import OperationalEntropyEnsembleTypes
import QIT.Information.Entropy.Holevo

noncomputable section
namespace QECOperational
open QECShor QECShor.BlockEnsembles Finset
variable {A B X I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

theorem holevo_units (e : Signals X) (f : X → Density B) :
    (toEnsemble e.w (f ∘ e.states)).holevoInformation * Real.log 2 =
      information entropy (@mixture _ _) f e := by
  exact finite_entropy_units QIT.State.vonNeumann entropy_units e f

theorem reverse_holevo_units (e : QIT.Ensemble I A) :
    e.holevoInformation * Real.log 2 =
      information entropy (@mixture _ _) id (ofEnsemble e) := by
  calc e.holevoInformation * Real.log 2 =
      (toEnsemble (ofEnsemble e).w (ofEnsemble e).states).holevoInformation * Real.log 2 := by
        cases e; rfl
       _ = _ := holevo_units (ofEnsemble e) (id : Density A → Density A)

#print axioms holevo_units
end QECOperational
