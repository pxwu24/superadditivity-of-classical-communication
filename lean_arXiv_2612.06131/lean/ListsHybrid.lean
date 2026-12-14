import Mathlib.MeasureTheory.Integral.Pi

/-! Replace one independent gate law at a time. This version only
requires exactness on the one-coordinate sections of the actual function. -/
namespace QECC.Construction
open MeasureTheory Finset
noncomputable section
variable {n : ℕ} {X : Fin (n+1) → Type*} [∀ i, MeasurableSpace (X i)]
  (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

def hybrid (s : Finset (Fin (n+1))) (j : Fin (n+1)) : Measure (X j) := if j ∈ s then ν j else μ j
instance hybridProbability (s : Finset (Fin (n+1))) (j : Fin (n+1)) :
    IsProbabilityMeasure (hybrid μ ν s j) := by unfold hybrid; split <;> infer_instance

theorem integral_by_digit (σ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (σ j)]
    (i : Fin (n+1)) (f : (∀ j, X j) → ℂ) (hf : Integrable f (Measure.pi σ)) :
    (∫ z, f z ∂Measure.pi σ) =
      ∫ t, ∫ z, f (i.insertNth z t) ∂σ i ∂Measure.pi (fun j => σ (i.succAbove j)) := by
  let e := (MeasurableEquiv.piFinSuccAbove X i).symm
  have hp := (measurePreserving_piFinSuccAbove σ i).symm
  have hi := (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hp.integral_comp e.measurableEmbedding f]
  exact integral_prod_symm _ hi

/-- If both gate laws integrate each section exactly for every choice of
the other gates, then their independent joint expectations agree. -/
theorem independent_gate_replacement (f : (∀ j, X j) → ℂ)
    (hf : ∀ s, Integrable f (Measure.pi (hybrid μ ν s)))
    (each : ∀ i (t : ∀ j, X (i.succAbove j)),
      (∫ z, f (i.insertNth z t) ∂μ i) = ∫ z, f (i.insertNth z t) ∂ν i) :
    (∫ p, f p ∂Measure.pi μ) = ∫ p, f p ∂Measure.pi ν := by
  have allsets (s : Finset (Fin (n+1))) :
      (∫ p, f p ∂Measure.pi (hybrid μ ν ∅)) = ∫ p, f p ∂Measure.pi (hybrid μ ν s) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      apply ih.trans
      rw [integral_by_digit (hybrid μ ν s) i f (hf s),
        integral_by_digit (hybrid μ ν (insert i s)) i f (hf _)]
      have rest : (fun j => hybrid μ ν (insert i s) (i.succAbove j)) =
          (fun j => hybrid μ ν s (i.succAbove j)) := by
        funext j
        simp [hybrid,Fin.succAbove_ne]
      rw [rest]
      simp only [hybrid,hi,if_false,Finset.mem_insert_self,ite_true]
      exact integral_congr_ae (Filter.Eventually.of_forall (each i))
  have initial : hybrid μ ν ∅ = μ := by funext j; simp [hybrid]
  have terminal : hybrid μ ν univ = ν := by funext j; simp [hybrid]
  simpa only [initial,terminal] using allsets univ

#print axioms independent_gate_replacement
end
end QECC.Construction
