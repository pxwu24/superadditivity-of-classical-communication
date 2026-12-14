import OperationalChannel
import OperationalEntropyEnsembles
import WordEndpoints
import QIT.Coding.Classical.HSW

/-! The independently optimized Holevo quantities use the same finite
ensembles and the same matrix channel, in bits and nats respectively. -/
namespace QECOperational
open QECShor QECShor.BlockEnsembles QECShor.WordKraus Matrix Finset
open scoped Matrix
noncomputable section
variable {A B I O K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def densityAction (N : QIT.Channel A B) (a : Density A) : Density B :=
  stateEquiv.symm (N.applyState (stateEquiv a))

theorem signal_holevo_bits (N : QIT.Channel A B) (e : Signals (Density A)) [DecidableEq e.label] :
    N.hswHolevoRate (toEnsemble e.w e.states) * Real.log 2 =
      information entropy (@mixture _ _) (densityAction N) e := by
  exact holevo_units e (densityAction N)

theorem optimized_holevo_bits [Nonempty A] [Nonempty B] (N : QIT.Channel A B) :
    QIT.Channel.holevoInformation.{0,0,0} N =
      chi entropy (@mixture _ _) (densityAction N) / Real.log 2 := by
  classical
  have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : BddAbove (Set.range (information entropy (@mixture _ _) (densityAction N))) :=
    ⟨_,fun _ ⟨e, he⟩ => he ▸ information_upper (densityAction N) e⟩
  apply le_antisymm
  · apply csSup_le N.holevoInformationValues_nonempty
    rintro y ⟨L,fl,dl,E,rfl⟩
    letI := fl
    letI := dl
    have hev : N.hswHolevoRate E * Real.log 2 =
        information entropy (@mixture _ _) (densityAction N) (ofEnsemble E) := by
      exact reverse_holevo_units (N.outputEnsemble E)
    exact (le_div_iff₀ hp).2 (hev.trans_le (le_csSup hb (Set.mem_range_self (ofEnsemble E))))
  · apply (div_le_iff₀ hp).2
    let a := QIT.Classical.basisState (Classical.choice (inferInstance : Nonempty A))
    let seed : Signals (Density A) := ⟨Unit,inferInstance,uniform Unit,fun _ => stateEquiv.symm a⟩
    apply csSup_le ⟨_,Set.mem_range_self seed⟩
    rintro y ⟨e,rfl⟩
    rw [← signal_holevo_bits N e]
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply le_csSup N.holevoInformationValues_bddAbove
    exact ⟨e.label,e.finite,Classical.decEq _,toEnsemble e.w e.states,rfl⟩

variable [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O] [Nonempty I] [Nonempty O]

theorem block_holevo_bits (V : K → Matrix O I ℂ) (h : ∑ k, (V k)ᴴ*V k=1) (n : ℕ) :
    QIT.Channel.blockHolevoInformation.{0,0,0} (ofKraus V h) n =
      blockChi (wordChannel V h) n / Real.log 2 := by
  letI : Nonempty (QIT.TensorPower I n) := Nonempty.map (labels I n).symm inferInstance
  letI : Nonempty (QIT.TensorPower O n) := Nonempty.map (labels O n).symm inferInstance
  have hf : densityAction ((ofKraus V h).tensorPower n) =
      pull (labels O n) ∘ (wordChannel V h n ∘ densityEquiv (labels I n)) := by
    funext x
    apply Subtype.ext
    exact word_compatibility V h n x.val
  rw [QIT.Channel.blockHolevoInformation, optimized_holevo_bits, hf, pull_chi,chi_input_equiv] <;> rfl

#print axioms block_holevo_bits
end
end QECOperational
