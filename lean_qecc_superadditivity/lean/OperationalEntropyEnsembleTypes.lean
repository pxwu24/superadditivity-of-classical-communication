import OperationalEntropyState
import QIT.Classical.Ensemble

noncomputable section
namespace QECOperational
open QECShor QECShor.BlockEnsembles Finset
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

/-- Convert arbitrary signal states with arbitrary finite, normalized
weights to the ensemble used in the operational coding theorem. -/
def toEnsemble (w : Probability I) (f : I → Density A) : QIT.Ensemble I A where
  probs i := (⟨w.p i,w.nonneg i⟩ : NNReal)
  weights_sum := by
    apply NNReal.eq
    change (↑(∑ i, (⟨w.p i,w.nonneg i⟩ : NNReal)) : ℝ) = 1
    exact (NNReal.coe_sum univ (fun i ↦ (⟨w.p i,w.nonneg i⟩ : NNReal))).trans w.total
  states i := stateEquiv (f i)

def ofEnsemble (e : QIT.Ensemble I A) : Signals (Density A) :=
  ⟨I,inferInstance,⟨fun i => (e.probs i : ℝ),fun i => (e.probs i).property,
    by exact_mod_cast e.weights_sum⟩,fun i => stateEquiv.symm (e.states i)⟩

theorem toEnsemble_average (w : Probability I) (f : I → Density A) :
    stateEquiv.symm (toEnsemble w f).averageState = mixture w f := by
  apply Subtype.ext
  rfl

theorem ensemble_roundtrip (e : QIT.Ensemble I A) :
    toEnsemble (ofEnsemble e).w (ofEnsemble e).states = e := by
  cases e; rfl

theorem finite_entropy_units {X : Type} (S : QIT.State A → ℝ)
    (hS : ∀ x,S x * Real.log 2 = entropy (stateEquiv.symm x))
    (e : Signals X) (f : X → Density A) :
    let q := toEnsemble e.w (f ∘ e.states)
    (S q.averageState - ∑ i, (q.probs i : ℝ) * S (q.states i)) * Real.log 2 =
      information entropy (@mixture _ _) f e := by
  dsimp only
  rw [sub_mul,hS,toEnsemble_average,Finset.sum_mul]
  change _ - ∑ i, ((e.w.p i * S (stateEquiv (f (e.states i)))) * Real.log 2) =
      _ - ∑ i, e.w.p i * entropy (f (e.states i))
  simp_rw [mul_assoc,hS,Equiv.symm_apply_apply]

end QECOperational
