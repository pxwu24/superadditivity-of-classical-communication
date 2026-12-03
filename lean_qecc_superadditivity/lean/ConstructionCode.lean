module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace QECC.Construction

open Finset

/-- Bits labelling the control register or the five paired data qubits. The
remaining data qubits are represented by a single computational basis index. -/
abbrev Mask := Fin 5 → Fin 2
abbrev Rest := Fin (2^40)
abbrev Amplitudes := Mask × Mask × Rest → ℂ

/-- The simultaneous bit flips X_Aj X_Bj act on amplitude coordinates by
translation by the same unit mask in each of the two registers. -/
def fixesMask (f : Amplitudes) (s : Mask) : Prop :=
  ∀ (a b : Mask) (z : Rest), f (a+s, b+s, z) = f (a,b,z)

def fiveCheckCode : Submodule ℂ Amplitudes where
  carrier := {f | ∀ j, fixesMask f (Pi.single j 1)}
  zero_mem' := by intro j a b z; rfl
  add_mem' := by
    intro f g hf hg j a b z
    exact congrArg₂ (· + ·) (hf j a b z) (hg j a b z)
  smul_mem' := by
    intro c f hf j a b z
    exact congrArg (fun x : ℂ ↦ c • x) (hf j a b z)

/-- The five generators fix an amplitude function exactly when every joint
mask translation does. -/
theorem fixes_all_masks {f : Amplitudes} (hf : f ∈ fiveCheckCode) (s : Mask) : fixesMask f s := by
  have hi (j : Fin 5) : fixesMask f (Pi.single j (s j)) := by
    have hbit : s j = 0 ∨ s j = 1 := by
      generalize s j = b
      fin_cases b <;> simp
    rcases hbit with h | h
    · rw [h, Pi.single_zero]; intro a b z; simp
    · rw [h]; exact hf j
  have hsum (u : Finset (Fin 5)) : fixesMask f (∑ j ∈ u, Pi.single j (s j)) := by
    induction u using Finset.induction_on with
    | empty => intro a b z; simp
    | @insert j u hj ih =>
      rw [Finset.sum_insert hj]
      intro a b z
      simp only [← add_assoc]
      exact (ih _ _ _).trans (hi j _ _ _)
  have hdecomp : (∑ j, Pi.single j (s j)) = s := by
    funext i
    simp only [Finset.sum_apply, Fintype.sum_pi_single]
  simpa only [hdecomp] using hsum univ

/-- Restriction to the zero control string identifies code amplitudes with all
45-qubit data amplitudes. The inverse transports amplitudes along the joint
bit-flip orbit. This equivalence computes the dimension without enumerating
2^50 basis vectors. -/
def decodeCode : fiveCheckCode ≃ₗ[ℂ] (Mask × Rest → ℂ) where
  toFun f p := f.val (0,p.1,p.2)
  invFun g := ⟨fun p ↦ g (p.2.1 - p.1,p.2.2), by
    intro j a b z
    change g ((b + Pi.single j 1) - (a + Pi.single j 1),z) = g (b-a,z)
    simp⟩
  left_inv f := by
    apply Subtype.ext
    funext p
    obtain ⟨a,b,z⟩ := p
    exact (by simpa using (fixes_all_masks f.property a 0 (b-a) z).symm)
  right_inv g := by ext p; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rank of the joint +1 eigenspace of the manuscript's five checks. -/
theorem five_check_dimension : Module.finrank ℂ fiveCheckCode = 2^45 := by
  rw [decodeCode.finrank_eq, Module.finrank_pi]
  simp [Mask, Rest, Fintype.card_pi]

end QECC.Construction
