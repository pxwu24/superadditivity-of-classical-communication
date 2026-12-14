import FiveQubit.FinalFoldLabels
import FiveQubit.FinalGateOrder

/-! The entry formula and the channel in the power order used in the Letter. -/
noncomputable section
namespace FiveQubit.FinalGate
open Matrix Finset Gates

def outputOrder (y : Fin 6 × F) : Output := (order y.1,y.2)

def letterK (i : Fin 6) (u : F) : Matrix (Fin 6 × F) Five ℂ :=
  (Fold.powerK i u).submatrix outputOrder id

theorem letter_entry (i : Fin 6) (u : F) (s : Fin 6) (b r h : F) :
    letterK i u (s,b) (slot (r,h)) =
    if s = i ∧ b = r-u then scale 6 * (J^i.val) (r+u) h else 0 := by
  change Fold.powerK i u (order s,b) (slot (r,h)) = _
  have he : order s = ofFin (idx i) ↔ s = i := order.injective.eq_iff
  simp only [Fold.powerK_entry,he]

theorem letter_high (i : Fin 6) (u : F) (y : Fin 6 × F) (j : Five) (hj : 25 ≤ j.val) :
    letterK i u y j = 0 := Fold.powerK_high i u (outputOrder y) j hj

theorem letter_order (ρ : State Five) :
    (phi ρ).mat = (Fold.phi ρ).mat.submatrix outputOrder outputOrder := by
  ext ⟨i,b⟩ ⟨j,c⟩
  change (State.flagged (fun k => single (Fold.fold ρ) (order k))).mat (i,b) (j,c) =
    (State.flagged (single (Fold.fold ρ))).mat (order i,b) (order j,c)
  simp only [State.flagged_apply,order.injective.eq_iff,Fintype.card_congr order]

/-- Exact equality for every input, including coherences in the high seven levels. -/
theorem letter_formula (ρ : State Five) :
    (phi ρ).mat = ∑ i : Fin 6, ∑ u : F,
      letterK i u * (ρ.mat + Fold.R * ρ.mat * Fold.Rᴴ) * (letterK i u)ᴴ := by
  let A := ρ.mat + Fold.R * ρ.mat * Fold.Rᴴ
  let f (s : Gates.Flag) := ∑ u : F, Fold.op ((s,u),false) * A * (Fold.op ((s,u),false))ᴴ
  rw [letter_order,Fold.channel_mat, Fintype.sum_prod_type]
  change (∑ s : Gates.Flag, f s).submatrix outputOrder outputOrder = _
  rw [← Equiv.sum_comp order f]
  ext y z
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,f,letterK,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rfl

end FiveQubit.FinalGate
