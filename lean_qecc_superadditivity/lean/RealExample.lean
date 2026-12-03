import RealAverage
import RealStabilizer
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

open Matrix Finset QECVerification QECC.Construction
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal

abbrev HalfData := Fin (2 ^ 44)

private def remainingLabels : HalfData ≃ (Fin 4 → Fin 2) × Rest :=
  Fintype.equivOfCardEq (by simp [HalfData, Rest, Fintype.card_pi])

/-- The left and right realification blocks are precisely the B₁ = 0 and
B₁ = 1 subspaces. The other four paired qubits and the remaining forty
qubits carry the same 44-bit basis labelling in both blocks. -/
def dataLabels : (HalfData ⊕ HalfData) ≃ DataRegister :=
  { toFun := Sum.elim (fun i => (Fin.cons 0 (remainingLabels i).1,(remainingLabels i).2))
      (fun i => (Fin.cons 1 (remainingLabels i).1,(remainingLabels i).2))
    invFun := fun p => if p.1 0 = 0 then Sum.inl (remainingLabels.symm (Fin.tail p.1,p.2))
      else Sum.inr (remainingLabels.symm (Fin.tail p.1,p.2))
    left_inv := by rintro (i|i) <;> simp
    right_inv := by
      rintro ⟨a,r⟩
      have h : a 0 = 0 ∨ a 0 = 1 := by generalize a 0 = b; fin_cases b <;> simp
      rcases h with h | h <;>
        simpa [h] using congrArg (fun f : Mask => (f,r)) (Fin.cons_self_tail a) }

def physicalFlip (a : Mask) := (flipMatrix a).submatrix dataLabels dataLabels

theorem physicalFlip_square (a : Mask) : physicalFlip a * physicalFlip a = 1 := by
  simp [physicalFlip, Matrix.submatrix_mul_equiv, flip_square, Matrix.submatrix_one_equiv]

theorem physicalFlip_isometry (a : Mask) : (physicalFlip a)ᴴ * physicalFlip a = 1 := by
  simp [physicalFlip, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, flip_adjoint,
    flip_square, Matrix.submatrix_one_equiv]

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- Lemma 1 with the physical Pauli flip encoder of the five-check construction.
All matrices on the left are explicitly defined by the quantification over Q. -/
theorem physical_defect_of_relative_average (Q : Mask → κ → unitary (Matrix HalfData HalfData ℂ))
    (ref : κ) :
    knillLaflammeDefect (fun i =>
      (physicalError Q ref i physicalFlip * encoder physicalFlip).submatrix
        (Fintype.equivFin (Mask × (HalfData ⊕ HalfData))).symm (Fintype.equivFin (HalfData ⊕ HalfData)).symm) =
      sSup (Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} => ‖weighted (relativeAverage Q) W.val‖)) := by
  have he (i : κ) : (physicalError Q ref i physicalFlip * encoder physicalFlip).submatrix
        (Fintype.equivFin (Mask × (HalfData ⊕ HalfData))).symm (Fintype.equivFin (HalfData ⊕ HalfData)).symm =
      finiteError Q ref i := by
    rw [physical_error_on_code Q ref i physicalFlip physicalFlip_square]
    rfl
  simp only [he]
  exact defect_of_relative_average Q ref

#print axioms physical_defect_of_relative_average
end QECReal
