import PlanComposition
import Mathlib.MeasureTheory.Integral.Pi

/-! Repeating any exact matrix or gate plan independently gives the
same entry-polynomial moments as the product law, in the prescribed
increasing digit order. -/
namespace QECC.Construction
open Finset MvPolynomial MeasureTheory
noncomputable section
variable {X σ : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X] [Fintype σ]
def arrayCoordinates (c : X → σ → ℂ) (n : ℕ) (x : Fin n → X) (s : Fin n × σ) := c (x s.1) s.2

private theorem cont_test {V S : Type} [TopologicalSpace V] [Fintype S] (c : V → S → ℂ)
    (hc : ∀ j, Continuous (fun v => c v j)) (f : MvPolynomial S ℂ) : Continuous (fun x => eval (c x) f) := by
  simp_rw [MvPolynomial.eval_eq']
  fun_prop

set_option maxHeartbeats 1200000 in
theorem independent_plan_design (p : Plan X) (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X → σ → ℂ) (hc : ∀ i, Continuous (fun x => c x i))
    (D : ℕ) (h : ExactPlan p μ c D) (n : ℕ) :
    ExactPlan (tabPlan n (fun _ => p)) (Measure.pi (fun _ : Fin n => μ)) (arrayCoordinates c n) D := by
  induction n with
  | zero =>
    intro f hf
    have eq (v : Fin 0 → X) : v = Fin.elim0 := Subsingleton.elim _ _
    simp_rw [eq]
    simp [tabPlan,purePlan,planAvg,avgC_nil,Function.comp_def]
  | succ n ih =>
    intro f hf
    let joint (z : X × (Fin n → X)) := eval (arrayCoordinates c (n+1) (Fin.cons z.1 z.2)) f
    let left (y : Fin n → X) (s : Fin (n+1) × σ) : MvPolynomial σ ℂ :=
      Fin.cases (motive := fun _ => MvPolynomial σ ℂ) (MvPolynomial.X s.2)
        (fun j => C (c (y j) s.2)) s.1
    let right (x : X) (s : Fin (n+1) × σ) : MvPolynomial (Fin n × σ) ℂ :=
      Fin.cases (C (c x s.2)) (fun j => MvPolynomial.X (j,s.2)) s.1
    have ld (y) (s) : (left y s).totalDegree ≤ 1 := by
      rcases s with ⟨j,a⟩; refine Fin.cases ?_ (fun j => ?_) j <;> simp [left]
    have rd (x) (s) : (right x s).totalDegree ≤ 1 := by
      rcases s with ⟨j,a⟩; refine Fin.cases ?_ (fun j => ?_) j <;> simp [right]
    have l (y : Fin n → X) : ∃ s : MvPolynomial σ ℂ, s.totalDegree ≤ D ∧ ∀ x, eval (c x) s = joint (x,y) := by
      refine ⟨_,(affine_substitution_degree f (left y) (ld _)).trans hf,?_⟩
      intro x
      rw [← eval_assoc]
      apply congrArg (fun z : Fin (n+1) × σ → ℂ => eval z f)
      funext ⟨i,a⟩
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [left,arrayCoordinates,Function.comp_def]
    have r (x : X) : ∃ s : MvPolynomial (Fin n × σ) ℂ, s.totalDegree ≤ D ∧
        ∀ y, eval (arrayCoordinates c n y) s = joint (x,y) := by
      refine ⟨_,(affine_substitution_degree f (right x) (rd _)).trans hf,?_⟩
      intro y
      rw [← eval_assoc]
      apply congrArg (fun z : Fin (n+1) × σ → ℂ => eval z f)
      funext ⟨i,a⟩
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [right,arrayCoordinates,Function.comp_def]
    have cc : Continuous joint := by
      exact cont_test (V := X × (Fin n → X)) (S := Fin (n+1) × σ)
        (fun z s => arrayCoordinates c (n+1) (Fin.cons z.1 z.2) s) (by
          rintro ⟨i,a⟩
          refine Fin.cases ?_ (fun j => ?_) i
          · exact (hc a).comp continuous_fst
          · exact (hc a).comp ((continuous_apply j).comp continuous_snd)) f
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    rw [← hp.integral_comp' (fun y => eval (arrayCoordinates c (n+1) y) f)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
    exact pair_sections_exact p _ μ _ c _ D h ih joint
      (cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => (cc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) l r

#print axioms independent_plan_design
end
end QECC.Construction
