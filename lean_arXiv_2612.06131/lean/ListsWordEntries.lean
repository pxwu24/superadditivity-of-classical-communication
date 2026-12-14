import ColumnLawSections
import GateSections
import GateQuadrature
import Mathlib.Tactic

noncomputable section
namespace QECC.ColumnLaw
open Matrix MvPolynomial QECC.Construction
open scoped Matrix

private theorem deeper_rot {n : ℕ} (t : Fin n) (c s : ℂ) :
    rotationAt (n+1) t.succ c s = embedMatrix (rotationAt n t c s) := rfl
private theorem deeper_phase {n : ℕ} (t : Fin n) (z : ℂ) :
    phaseAt (n+1) t.succ z = embedMatrix (phaseAt n t z) := rfl
private theorem two_step_ne_one {n : ℕ} (i : Fin n) : i.succ.succ ≠ (1:Fin (n+2)) := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh
private theorem one_ne_two_step {n : ℕ} (i : Fin n) : (1:Fin (n+2)) ≠ i.succ.succ := (two_step_ne_one i).symm

/-- The matrix at the variable rotation in the physical word is precisely
the real two-variable plane polynomial, entry by entry. -/
theorem rotationAt_entries (n : ℕ) (k : Fin n) (c s : ℂ) (i j : Fin (n+1)) :
    rotationAt n k c s i j = eval (localValues c s) (planePoly k.castSucc k.succ i j) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun t ↦ ?_) k
    · refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun p ↦ ?_) a) i <;>
        refine Fin.cases ?_ (fun b ↦ Fin.cases ?_ (fun q ↦ ?_) b) j <;>
        simp [rotationAt,headGate,planePoly,localValues,Matrix.one_apply,two_step_ne_one,one_ne_two_step] <;> split_ifs <;> simp_all
    · refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
        simp [deeper_rot,embedMatrix,Fin.castSucc_succ,planePoly,localValues,ih]

/-- Every one-site phase in the physical word agrees with the designated
formal forward or conjugate variable. -/
theorem phaseAt_entries (n : ℕ) (k : Fin n) (v : Bool → ℂ) (b : Bool) (i j : Fin n) :
    phaseAt n k (v b) i j = eval v (phasePoly k b i j) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun t ↦ ?_) k
    · refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun d ↦ ?_) j <;>
        simp [phaseAt,headPhase,diagonal_apply,phasePoly] <;> split_ifs <;> simp_all
    · refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun d ↦ ?_) j <;>
        simp [deeper_phase,embedMatrix,phasePoly,ih]

end QECC.ColumnLaw
