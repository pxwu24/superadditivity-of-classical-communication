import FiveQubit.Gates
import Mathlib.Tactic.FinCases

/-! Gate and flag data of the final Letter. The supplementary gate table
numbers flags by powers of J. The proof core uses field coordinates.
The permutation idx sends the power index to the field-coordinate index. -/
noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix ZMod

def J : Matrix F F ℂ := Matrix.of fun y h =>
  scale 5 * stdAddChar (2*(y^2+y*h+h^2))

def idx : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 4
  | 2 => 2
  | 3 => 5
  | 4 => 1
  | 5 => 3

def α : Fin 6 → F
  | 0 => 0
  | 1 => -1
  | 2 => 1
  | 3 => 0
  | 4 => -1
  | 5 => 1

def β : Fin 6 → F
  | 0 => 1
  | 1 => 2
  | 2 => -2
  | 3 => -1
  | 4 => -2
  | 5 => 2

def sign (i : Fin 6) : ℂ := if i=0 ∨ i=3 then 1 else -1

theorem idx_inv : ∀ i, idx (idx i) = i := by decide +kernel

def perm : Fin 6 ≃ Fin 6 where
  toFun := idx
  invFun := idx
  left_inv := idx_inv
  right_inv := idx_inv

theorem norm : ∀ i, α i ^ 2 - 2*(β i)^2 = -2 := by decide +kernel

end FiveQubit.FinalGate
