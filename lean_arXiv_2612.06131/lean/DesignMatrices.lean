import PlanComposition
import MeanLaw
import ColumnLawLift

/-! Complex entry moment designs are closed under multiplication of
independent unitary matrices and embedding the complementary block.
No moment condition is assumed on the resulting product. -/
namespace QECC.Construction
open Matrix MvPolynomial Finset MeasureTheory
open scoped Matrix QECMean
noncomputable section
abbrev MatrixVar (D : Type) := D × D × Bool
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "G" => unitary (Matrix D D ℂ)

def mark (b : Bool) : ℂ →+* ℂ := if b then starRingEnd ℂ else RingHom.id _
def matCoords (g : G) (s : MatrixVar D) := mark s.2.2 ((g : Matrix D D ℂ) s.1 s.2.1)

theorem continuous_mat_coord (s : MatrixVar D) : Continuous (fun g : G => matCoords g s) := by
  rcases s with ⟨i,j,b⟩
  have h : Continuous (fun g : G => (g : Matrix D D ℂ) i j) := continuous_subtype_val.matrix_elem i j
  cases b
  · exact h
  · exact h.star

theorem map_average {A B : Type} (p : Plan A) (m : A → B) (f : B → ℂ) :
    planAvg (mapPlan p m) f = planAvg p (fun a => f (m a)) := rfl

theorem continuous_mat_test (p : MvPolynomial (MatrixVar D) ℂ) : Continuous (fun g : G => eval (matCoords g) p) := by
  simp_rw [MvPolynomial.eval_eq']
  have h := continuous_mat_coord (D:=D)
  fun_prop

def matSection (g : G) (fixedLeft : Bool) (s : MatrixVar D) : MvPolynomial (MatrixVar D) ℂ :=
  if fixedLeft then ∑ i, C (matCoords g (s.1,i,s.2.2)) * X (i,s.2.1,s.2.2)
  else ∑ i, X (s.1,i,s.2.2) * C (matCoords g (i,s.2.1,s.2.2))

theorem matSection_affine (g : G) (side : Bool) (s : MatrixVar D) : (matSection g side s).totalDegree ≤ 1 := by
  unfold matSection
  split <;> apply totalDegree_finsetSum_le <;> intro i hi <;> exact (totalDegree_mul ..).trans (by simp)

theorem eval_matSection (g v : G) (side : Bool) (s : MatrixVar D) :
    eval (matCoords v) (matSection g side s) = matCoords (if side then g*v else v*g) s := by
  rcases s with ⟨i,j,b⟩
  cases side <;> simp [matSection,matCoords,Matrix.mul_apply]

theorem product_design (p q : Plan G) (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Dg : ℕ) (hp : ExactPlan p μ matCoords Dg) (hq : ExactPlan q ν matCoords Dg) :
    ExactPlan (mapPlan (pairPlan p q) (fun z => z.1*z.2)) ((μ.prod ν).map (fun z => z.1*z.2)) matCoords Dg := by
  intro f hf
  let s (u : G) (b : Bool) := f.eval₂ C (matSection u b)
  have sd (u : G) (b : Bool) : (s u b).totalDegree ≤ Dg :=
    (affine_substitution_degree f _ (matSection_affine _ _)).trans hf
  have sv (u v : G) (b : Bool) : eval (matCoords v) (s u b) = eval (matCoords (if b then u*v else v*u)) f := by
    rw [show s u b = f.eval₂ C (matSection u b) from rfl, ← eval_assoc]
    apply congrArg (fun val : MatrixVar D → ℂ => eval val f)
    funext o
    exact eval_matSection u v b o
  have cf := (continuous_mat_test f).comp (continuous_fst.mul continuous_snd : Continuous (fun z : G×G => z.1*z.2))
  have hm : Measurable (fun z : G×G => z.1*z.2) := (continuous_fst.mul continuous_snd).measurable
  rw [map_average,integral_map hm.aemeasurable (continuous_mat_test f).aestronglyMeasurable]
  exact pair_sections_exact p q μ ν matCoords matCoords Dg hp hq _
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (cf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun y => ⟨_,sd y false,fun x => sv y x false⟩) (fun x => ⟨_,sd x true,fun y => sv x y true⟩)

open QECC.ColumnLaw
def complementVar (n : ℕ) (x : MatrixVar (Fin (n+1))) : MvPolynomial (MatrixVar (Fin n)) ℂ :=
  Fin.cases (Fin.cases 1 (fun _ => 0) x.2.1)
    (fun i => Fin.cases 0 (fun j => X (i,j,x.2.2)) x.2.1) x.1

theorem complement_var_affine (n : ℕ) (x : MatrixVar (Fin (n+1))) : (complementVar n x).totalDegree ≤ 1 := by
  rcases x with ⟨i,j,b⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [complementVar]

theorem complement_var_eval (n : ℕ) (v : U (Fin n)) (x : MatrixVar (Fin (n+1))) :
    eval (matCoords v) (complementVar n x) = matCoords (finComplement n v) x := by
  rcases x with ⟨i,j,b⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [complementVar,matCoords]

theorem embedded_design (n : ℕ) (p : Plan (U (Fin n))) (μ : Measure (U (Fin n))) (Dg : ℕ)
    (h : ExactPlan p μ matCoords Dg) :
    ExactPlan (mapPlan p (finComplement n)) (μ.map (finComplement n)) matCoords Dg := by
  intro f hf
  let q := f.eval₂ C (complementVar n)
  have deg := (affine_substitution_degree f _ (complement_var_affine n)).trans hf
  have val (v : U (Fin n)) : eval (matCoords v) q = eval (matCoords (finComplement n v)) f := by
    rw [show q = f.eval₂ C (complementVar n) from rfl, ← eval_assoc]
    apply congrArg (fun z : MatrixVar (Fin (n+1)) → ℂ => eval z f)
    exact funext (complement_var_eval n v)
  rw [map_average,integral_map (continuous_finComplement n).measurable.aemeasurable (continuous_mat_test f).aestronglyMeasurable]
  simpa only [val] using h q deg

#print axioms product_design
#print axioms embedded_design
end
end QECC.Construction
