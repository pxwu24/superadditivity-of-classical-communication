module
public import ColumnLawPolar
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Real

def firstAxis (n : ℕ) : Fin (n+1) → ℂ := Fin.cons 1 0

/-- One Givens rotation on the first two coordinates. The rest are fixed. -/
def rotateHead {n : ℕ} (c s : ℂ) (x : Fin (n+2) → ℂ) : Fin (n+2) → ℂ :=
  Fin.cons (c*x 0-s*x 1) (Fin.cons (s*x 0+c*x 1) (Fin.tail (Fin.tail x)))

/-- The actual ordered sweep G_n ... G_1, applied to an arbitrary column:
act on the head pair, then continue on the tail. -/
def sweep : (n : ℕ) → (Fin n → ℂ) → (Fin n → ℂ) → (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)
  | 0,_,_,x => x
  | n+1,c,s,x =>
    let y := rotateHead (c 0) (s 0) x
    Fin.cons (y 0) (sweep n (Fin.tail c) (Fin.tail s) (Fin.tail y))

private theorem rotate_smul {n : ℕ} (c s a : ℂ) (x : Fin (n+2) → ℂ) :
    rotateHead c s (a • x) = a • rotateHead c s x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;>
    simp [rotateHead,Pi.smul_apply, smul_eq_mul, Fin.tail] <;> ring

theorem sweep_smul (n : ℕ) (c s : Fin n → ℂ) (a : ℂ) (x : Fin (n+1) → ℂ) :
    sweep n c s (a • x) = a • sweep n c s x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sweep, rotate_smul]
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact congrFun (ih (Fin.tail c) (Fin.tail s) (Fin.tail (rotateHead (c 0) (s 0) x))) j

theorem first_sweep_succ (n : ℕ) (c s : Fin (n+1) → ℂ) :
    sweep (n+1) c s (firstAxis (n+1)) =
      Fin.cons (c 0) (s 0 • sweep n (Fin.tail c) (Fin.tail s) (firstAxis n)) := by
  have h : rotateHead (c 0) (s 0) (firstAxis (n+1)) = Fin.cons (c 0) (s 0 • firstAxis n) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;>
      simp [rotateHead, firstAxis, Fin.tail, Pi.smul_apply]
  simp [sweep,h,sweep_smul]

/-- First column of the phase diagonal followed by the physical rotation
sweep. The independent complement unitary acts trivially on firstAxis. -/
def sweepColumn (n : ℕ) (c s : Fin n → ℂ) (θ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ :=
  cis (θ i) * sweep n c s (firstAxis n) i

theorem sweepColumn_succ (n : ℕ) (c s : Fin (n+1) → ℂ) (θ : Fin (n+2) → ℝ) :
    sweepColumn (n+1) c s θ =
      Fin.cons (c 0 * cis (θ 0)) (s 0 • sweepColumn n (Fin.tail c) (Fin.tail s) (Fin.tail θ)) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [sweepColumn, first_sweep_succ, Fin.tail, Pi.smul_apply, smul_eq_mul] <;> ring

end QECC.ColumnLaw
