import FiveQubit.FinalGate
import FiveQubit.FinalFoldChannels

/-! ## Explicit power order at the channel output
The one-use and two-use maps below put flags in the order of Table I.
The proof transports each ensemble's Holevo information, so no attainment
of the optimal input is needed. -/

noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset

section Permutation
variable {I T S X : Type} [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype S] [DecidableEq S] [Nonempty S]

theorem entropy_reflag (e : S ≃ T) (s : T → State I) :
    (State.flagged (fun k => s (e k))).entropy = (State.flagged s).entropy := by
  rw [State.entropy_flagged,State.entropy_flagged,Fintype.card_congr e,
    Equiv.sum_comp e (fun k => (s k).entropy)]

theorem info_reflag (e : S ≃ T) (s : X → T → State I) (E : Ensemble X) :
    info (fun x => State.flagged (fun k => s x (e k))) E =
    info (fun x => State.flagged (s x)) E := by
  simp only [info, average, Function.comp_def, entropy_reflag e]
  rw [State.blend_flagged E.p E.nonneg E.normalized (fun j k => s (E.msg j) (e k)),
    State.blend_flagged E.p E.nonneg E.normalized (fun j => s (E.msg j))]
  exact congrArg (fun a => (a-∑ j, E.p j * (State.flagged (s (E.msg j))).entropy) /
      Real.log 2) (entropy_reflag e (fun k =>
        State.blend E.p E.nonneg E.normalized (fun j => s (E.msg j) k)))

end Permutation

def order : Fin 6 ≃ Gates.Flag where
  toFun i := ofFin (idx i)
  invFun i := idx i
  left_inv := idx_inv
  right_inv := idx_inv

def order₂ := Equiv.prodCongr order order

def phi (ρ : State (Fin 32)) := State.flagged (fun i => single (Fold.fold ρ) (order i))
def phi₂ (ρ : State Ten) := State.flagged (fun p => pair (Fold.fold₂ ρ) (order₂ p))

theorem entropy_one (ρ : State (Fin 32)) :
    (phi ρ).entropy = (Fold.phi ρ).entropy :=
  entropy_reflag order (single (Fold.fold ρ))

theorem entropy_two (ρ : State Ten) :
    (phi₂ ρ).entropy = (Fold.phi₂ ρ).entropy :=
  entropy_reflag order₂ (pair (Fold.fold₂ ρ))

theorem info_one (E : Ensemble (State (Fin 32))) :
    info phi E = info Fold.phi E :=
  info_reflag order (fun ρ => single (Fold.fold ρ)) E

theorem info_two (E : Ensemble (State Ten)) :
    info phi₂ E = info Fold.phi₂ E :=
  info_reflag order₂ (fun ρ => pair (Fold.fold₂ ρ)) E

theorem chi_one : chi phi = chi Fold.phi := by
  rw [chi,funext info_one]
  rfl

theorem chi_two : chi phi₂ = chi Fold.phi₂ := by
  rw [chi,funext info_two]
  rfl

theorem min_one : minOutput phi = minOutput Fold.phi := by
  simp only [minOutput,entropy_one]

theorem min_two : minOutput phi₂ = minOutput Fold.phi₂ := by
  simp only [minOutput,entropy_two]

end FiveQubit.FinalGate
