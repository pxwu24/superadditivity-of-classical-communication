import AlgebraicNodes
import ColumnLawCircuitWord
import Mathlib.Tactic

namespace QECC.Algebraic
open Matrix Finset QECC.ColumnLaw
open scoped Matrix
noncomputable section

def numbers (F : Type*) [Field F] [CharZero F] : Subfield F where
  carrier := {z | IsAlgebraic ℤ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' := IsAlgebraic.add
  mul_mem' := IsAlgebraic.mul
  neg_mem' := IsAlgebraic.neg
  inv_mem' := fun _ hx => IsAlgebraic.inv hx

theorem ofReal {x : ℝ} (h : x ∈ numbers ℝ) : (x : ℂ) ∈ numbers ℂ :=
  IsAlgebraic.algHom Complex.ofRealHom.toIntAlgHom h
theorem ofReal_iff (x : ℝ) : (x:ℂ) ∈ numbers ℂ ↔ x ∈ numbers ℝ :=
  isAlgebraic_algHom_iff Complex.ofRealHom.toIntAlgHom Complex.ofReal_injective
theorem conj {x : ℂ} (hx : x ∈ numbers ℂ) : star x ∈ numbers ℂ :=
  IsAlgebraic.algHom (starRingEnd ℂ).toIntAlgHom hx

def entriesIn {I J : Type*} (M : Matrix I J ℂ) : Prop := ∀ i j, M i j ∈ numbers ℂ
theorem matrix_mul {I J K : Type*} [Fintype J] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (h : entriesIn A) (g : entriesIn B) : entriesIn (A*B) :=
  fun i j => (numbers ℂ).sum_mem fun k _ => (numbers ℂ).mul_mem (h i k) (g k j)
theorem matrix_one {I : Type*} [DecidableEq I] : entriesIn (1 : Matrix I I ℂ) := by
  intro i j
  simp only [Matrix.one_apply]; split <;> simp [numbers]
theorem embed {n : ℕ} {A : Mat n} (h : entriesIn A) : entriesIn (embedMatrix A) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [embedMatrix,h,entriesIn] <;> first | exact h _ _ | exact (numbers ℂ).zero_mem | exact (numbers ℂ).one_mem
theorem head {n : ℕ} {c s : ℂ} (hc : c ∈ numbers ℂ) (hs : s ∈ numbers ℂ) : entriesIn (headGate n c s) := by
  intro i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun a => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) j <;>
    simp [headGate,hc,hs,Matrix.one_apply] <;> split <;> simp
theorem rotation {n : ℕ} {c s : Fin n → ℂ} (hc : ∀ i,c i ∈ numbers ℂ) (hs : ∀ i,s i ∈ numbers ℂ) :
    entriesIn (rotationWord n c s).prod := by
  induction n with
  | zero => exact matrix_one
  | succ n ih =>
    rw [rotationWord,List.prod_append,← map_list_prod]
    simpa only [List.prod_cons,List.prod_nil,mul_one,embedHom,MonoidHom.coe_mk,OneHom.coe_mk] using
      matrix_mul (embed (ih (c:=Fin.tail c) (s:=Fin.tail s) (fun i => hc i.succ) (fun i => hs i.succ)))
        (head (hc 0) (hs 0))

theorem sample {n : ℕ} (p : Signs n × QECC.ColumnLaw.Angles n) (h : allowed p.2)
    (hc : ∀ i,Real.sqrt (p.2.1 i) ∈ numbers ℝ) (hs : ∀ i,Real.sqrt (1-p.2.1 i) ∈ numbers ℝ)
    (hp : ∀ i,cis (p.2.2 i) ∈ numbers ℂ) : entriesIn (sampleLayer n p : Mat (n+1)) := by
  rw [← sampledWord_prod p h,sampledWord,layerWord,List.prod_append,phaseWord_prod]
  apply matrix_mul
  · intro i j
    simp only [diagonal_apply,Function.comp_apply]; split <;> simp [hp]
  · have sg (b : Bool) : signR b ∈ numbers ℝ := by cases b <;> simp [signR]
    exact rotation (fun i => ofReal ((numbers ℝ).mul_mem (sg _) (hc i)))
      (fun i => ofReal ((numbers ℝ).mul_mem (sg _) (hs i)))
end
end QECC.Algebraic
