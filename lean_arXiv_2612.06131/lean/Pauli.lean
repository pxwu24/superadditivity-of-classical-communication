module
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
@[expose] public section

/-! The qubit Pauli twirl in the computational basis, for any number of qubits. -/
namespace QECPauli
open Finset Matrix
open scoped Matrix
abbrev Bits (b : ℕ) := Fin b → Fin 2
def sgn (x : Fin 2) : ℂ := if x = 0 then 1 else -1
private theorem sgn_add (x y : Fin 2) : sgn (x+y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y <;> norm_num [sgn]
def character {b : ℕ} (v i : Bits b) : ℂ := sgn (∑ q, v q * i q)
private theorem char_sq {b : ℕ} (v i : Bits b) : character v i * character v i = 1 := by
  simp only [character, sgn]; split <;> norm_num
private theorem char_real {b : ℕ} (v i : Bits b) : star (character v i) = character v i := by
  simp only [character, sgn]; split <;> simp
private theorem char_add {b : ℕ} (v w i : Bits b) :
    character (v+w) i = character v i * character w i := by
  simp [character, add_mul, sum_add_distrib, sgn_add]
private theorem char_unit {b : ℕ} (q : Fin b) (i : Bits b) :
    character (Pi.single q 1) i = sgn (i q) := by
  simp [character, Pi.single_apply, ite_mul]

theorem orthogonality {b : ℕ} (i j : Bits b) :
    ∑ v, character v i * character v j = if i=j then (2:ℂ)^b else 0 := by
  classical
  split_ifs with h
  · subst j
    simp [char_sq, Bits, Fintype.card_pi]
  · obtain ⟨q,hq⟩ : ∃ q, i q ≠ j q := Function.ne_iff.mp h
    have hsign : sgn (i q) * sgn (j q) = -1 := by
      generalize h₁ : i q = x at *
      generalize h₂ : j q = y at *
      fin_cases x <;> fin_cases y <;> first | contradiction | norm_num [sgn]
    let m : Bits b := Pi.single q 1
    let f := fun v : Bits b => character v i * character v j
    have hflip (v : Bits b) : f (v+m) = -f v := by
      dsimp [f, m]
      rw [char_add, char_add, char_unit, char_unit]
      linear_combination character v i * character v j * hsign
    have hsum := Equiv.sum_comp (Equiv.addRight m) f
    change (∑ v, f (v+m)) = ∑ v, f v at hsum
    simp_rw [hflip] at hsum
    rw [sum_neg_distrib] at hsum
    exact neg_eq_self.mp hsum

/-- Matrix of X^u Z^v. The entry in column j has phase (-1)^(v⋅j);
the nonzero column in row i is j=i+u, since every translation is an involution. -/
def pauli {b : ℕ} (u v : Bits b) : Matrix (Bits b) (Bits b) ℂ :=
  fun i j => if j = i+u then character v j else 0

theorem conjugate_entry {b : ℕ} (u v i j : Bits b) (A : Matrix (Bits b) (Bits b) ℂ) :
    (pauli u v * A * (pauli u v)ᴴ) i j =
      (character v (i+u) * character v (j+u)) * A (i+u) (j+u) := by
  have starPhase (l : Bits b) :
      starRingEnd ℂ (if l = j+u then character v l else 0) =
        if l = j+u then character v l else 0 := by
    split
    · exact char_real v l
    · exact map_zero _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pauli, starPhase, ite_mul, mul_ite,
    mul_comm, mul_left_comm, mul_assoc]

theorem pauli_unitary {b : ℕ} (u v : Bits b) :
    pauli u v ∈ unitary (Matrix (Bits b) (Bits b) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change pauli u v * (pauli u v)ᴴ = 1
  ext i j
  have h := conjugate_entry u v i j 1
  by_cases hij : i = j
  · subst j
    simpa [Matrix.one_apply, char_sq] using h
  · simpa [Matrix.one_apply, hij] using h

/-- Unnormalized twirl. Dividing by 4^b gives (Tr A / 2^b) I. -/
theorem twirl {b : ℕ} (A : Matrix (Bits b) (Bits b) ℂ) :
    (∑ u : Bits b, ∑ v : Bits b, pauli u v * A * (pauli u v)ᴴ) =
      ((2:ℂ)^b * A.trace) • (1 : Matrix (Bits b) (Bits b) ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, conjugate_entry, ← Finset.sum_mul, orthogonality,
    add_left_inj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [ite_true, eq_self, mul_one, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) (fun t => A t t)
  · simp [h]

#print axioms twirl
#print axioms pauli_unitary
end QECPauli
