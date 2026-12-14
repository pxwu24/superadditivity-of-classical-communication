import FiveQubit.FinalFoldFormula
import FiveQubit.FinalGate

/-! The 32-column Kraus operators, with the power numbering of the Letter. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates FinalGate

def powerK (i : Fin 6) (u : F) := op ((ofFin (idx i),u),false)

theorem op_entry (p : Env) (d : Bool) (y : Output) (j : Five) :
    op (p,d) y j = if branch j = d then K p y (destination j) else 0 := by
  simp only [op,Matrix.mul_apply,foldK,Matrix.of_apply,mul_ite,mul_zero,mul_one,
    sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,ite_true]

theorem powerK_entry (i : Fin 6) (u : F) (s : Gates.Flag) (b r h : F) :
    powerK i u (s,b) (slot (r,h)) =
    if s = ofFin (idx i) ∧ b = r-u then scale 6 * (J^i.val) (r+u) h else 0 := by
  rw [powerK,op_entry,(low_slot (r,h)).1,ite_eq_left rfl,(low_slot (r,h)).2,K_power]

theorem powerK_high (i : Fin 6) (u : F) (y : Output) (j : Five) (hj : 25 ≤ j.val) :
    powerK i u y j = 0 := by
  simp [powerK,op_entry,branch,hj]

theorem powerK_R (i : Fin 6) (u : F) (y : Output) (j : Five) :
    (powerK i u * R) y j =
      if 25 ≤ j.val then powerK i u y (slot (destination j)) else 0 := by
  rw [powerK,← op_high,op_entry,op_entry,(low_slot (destination j)).1,
    (low_slot (destination j)).2]
  simp [branch]

end FiveQubit.Fold
