module
public import ColumnLawIsometry
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Matrix
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

@[simp] theorem zeroNeSucc {n : ℕ} (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm

/-- Include a matrix as the lower-right block, acting trivially on the
new first coordinate. The map preserves arbitrary ordered products. -/
def embedMatrix {n : ℕ} (A : Mat n) : Mat (n+1) :=
  Fin.cons (Fin.cons 1 0) (fun i ↦ Fin.cons 0 (A i))

def embedHom (n : ℕ) : Mat n →* Mat (n+1) where
  toFun := embedMatrix
  map_one' := by
    ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [embedMatrix,Matrix.one_apply]
  map_mul' A B := by
    ext i j
    conv_rhs => rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [embedMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

theorem embed_mulVec {n : ℕ} (A : Mat n) (x : Fin (n+1) → ℂ) :
    embedMatrix A *ᵥ x = Fin.cons (x 0) (A *ᵥ Fin.tail x) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [embedMatrix,mulVec,dotProduct,Fin.sum_univ_succ,Fin.tail]

def headGate (n : ℕ) (c s : ℂ) : Mat (n+2) :=
  Fin.cons (Fin.cons c (Fin.cons (-s) 0))
    (Fin.cons (Fin.cons s (Fin.cons c 0)) (fun i ↦ Fin.cons 0 (Fin.cons 0 ((1 : Mat n) i))))

theorem headGate_action {n : ℕ} (c s : ℂ) (x : Fin (n+2) → ℂ) :
    headGate n c s *ᵥ x = rotateHead c s x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;>
    simp [headGate,rotateHead,mulVec,dotProduct,Fin.sum_univ_succ,Fin.tail,Matrix.one_apply,sub_eq_add_neg]

/-- Rightmost (earliest) rotation acts on the first adjacent pair. The rest
of the word is recursively embedded on the remaining coordinates. -/
def rotationWord : (n : ℕ) → (Fin n → ℂ) → (Fin n → ℂ) → List (Mat (n+1))
  | 0,_,_ => []
  | n+1,c,s => (rotationWord n (Fin.tail c) (Fin.tail s)).map (embedHom (n+1)) ++ [headGate n (c 0) (s 0)]

theorem rotationWord_action (n : ℕ) (c s : Fin n → ℂ) (x : Fin (n+1) → ℂ) :
    (rotationWord n c s).prod *ᵥ x = sweep n c s x := by
  induction n with
  | zero => simp [rotationWord,sweep]
  | succ n ih =>
    rw [rotationWord,List.prod_append,← map_list_prod]
    simp only [List.prod_cons,List.prod_nil,mul_one,← mulVec_mulVec,headGate_action]
    change embedMatrix _ *ᵥ _ = _
    rw [embed_mulVec,ih]
    rfl

/-- A phase gate which acts on the head coordinate only. -/
def headPhase (n : ℕ) (z : ℂ) : Mat (n+1) := diagonal (Fin.cons z 1)

def phaseWord : (n : ℕ) → (Fin n → ℂ) → List (Mat n)
  | 0,_ => []
  | n+1,z => headPhase n (z 0) :: (phaseWord n (Fin.tail z)).map (embedHom n)

theorem phaseWord_prod (n : ℕ) (z : Fin n → ℂ) : (phaseWord n z).prod = diagonal z := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    rw [phaseWord,List.prod_cons,← map_list_prod,ih]
    ext i j
    change ((diagonal (Fin.cons (z 0) (1 : Fin n → ℂ)) : Mat (n+1)) *
      embedMatrix (diagonal (Fin.tail z)) : Mat (n+1)) i j = diagonal z i j
    rw [diagonal_mul]
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;>
      simp [embedMatrix,diagonal_apply,Fin.tail]

def layerWord {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) : List (Mat (n+1)) :=
  phaseWord (n+1) (cis ∘ θ) ++ rotationWord n (fun j ↦ (c j:ℂ)) (fun j ↦ (s j:ℂ))

theorem layerWord_action {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (x : Fin (n+1) → ℂ) :
    (layerWord c s θ).prod *ᵥ x = layerAction c s θ x := by
  rw [layerWord,List.prod_append,phaseWord_prod,← mulVec_mulVec,rotationWord_action]
  funext i
  exact mulVec_diagonal _ _ i

end QECC.ColumnLaw
