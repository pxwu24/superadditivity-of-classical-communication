import ObjectivePolynomial
import RandomWitness

/-! The successful Haar witness contains the concrete open polynomial
sublevel set of the paper's objective. Its mass has the certified bound. -/
namespace QECDetector
open QECC.Construction QECMean QECReal MeasureTheory Metric MvPolynomial
open scoped QECMean
noncomputable section
variable {A I D : Type*} [Fintype A] [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
  [Nonempty D] [Nontrivial (WeightSpace I)]

theorem objective_continuous : Continuous (fun Q : A → I → unitary (Matrix D D ℂ) => objective Q) := by
  obtain ⟨p,_,ev⟩ := actual_objective_polynomial (A:=A) (I:=I) (D:=D)
  have hc (s : EntryVar A I D) : Continuous (fun Q : A→I→unitary (Matrix D D ℂ) => entries Q s) := by
    rcases s with ⟨a,i,u,v,b⟩
    have chooseU : Continuous (fun Q : A→I→unitary (Matrix D D ℂ) => Q a i) :=
      (continuous_apply i).comp (continuous_apply a)
    have hv := (continuous_subtype_val.matrix_elem u v).comp chooseU
    cases b
    · exact hv
    · exact hv.star
  have cp : Continuous (fun Q : A→I→unitary (Matrix D D ℂ) => eval (entries Q) p) := by
    simp_rw [MvPolynomial.eval_eq']
    fun_prop
  have h := Complex.continuous_re.comp cp
  simpa only [Function.comp_def,ev,Complex.ofReal_re] using h

theorem actual_success_sublevel :
    IsOpen {q : ArrayQ | objective q < 1} ∧
      1-2/(10:ℝ)^12 < physicalLaw.real {q : ArrayQ | objective q < 1} ∧
      ∀ q : ArrayQ, objective q < 1 → successful q := by
  have h := objective_continuous (A:=Mask) (I:=ErrorIndex) (D:=HalfData)
  have hi := integrable_objective (D:=HalfData) (I:=ErrorIndex) (Fintype.card_fin _) (Fintype.card_fin _)
  have he : (objective (α:=Mask) (κ:=ErrorIndex) (D:=HalfData)) ∘ relabelControls =
      objective (α:=Fin 32) (κ:=ErrorIndex) (D:=HalfData) := funext relabelControls_objective
  have int : Integrable (fun q : ArrayQ => objective q) physicalLaw := by
    apply (relabelControls_preserves.integrable_comp_emb relabelControls.measurableEmbedding).mp
    rwa [he]
  exact ⟨isOpen_lt h continuous_const, markov_success physicalLaw objective _ int objective_nonneg
    (fun _ hh => hh) QECPaper.physical_haar_objective_mean, successful_of_objective⟩

#print axioms actual_success_sublevel
end
end QECDetector
