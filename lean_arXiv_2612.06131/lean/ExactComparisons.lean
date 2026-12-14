import AlgebraicPlan
import AlgebraicObjective

namespace QECC.Algebraic
open QECC.Construction QECDetector
noncomputable section

/-- Both sides of every candidate comparison, at every prefix of the list. -/
def algebraicComparisons : (ls : List GateList) → (Digits ls → ℝ) → Prop
  | [],f => f () ∈ numbers ℝ
  | g::ls,f => listMean (g::ls) f ∈ numbers ℝ ∧
      ∀ i : Fin (g.last+1), listMean ls (fun d => f (i,d)) ∈ numbers ℝ ∧
        algebraicComparisons ls (fun d => f (i,d))

theorem comparisons_of_leaves (ls : List GateList) (h : ∀ g ∈ ls, ∀ i,g.weight i ∈ numbers ℝ)
    (f : Digits ls → ℝ) (hf : ∀ d,f d ∈ numbers ℝ) : algebraicComparisons ls f := by
  induction ls with
  | nil => exact hf ()
  | cons g ls ih =>
    have ht : ∀ l ∈ ls,∀ i,l.weight i ∈ numbers ℝ := fun l hl => h l (List.mem_cons_of_mem _ hl)
    exact ⟨mean_algebraic _ h f hf,fun i => ⟨mean_algebraic ls ht _ (fun d => hf (i,d)),
      ih ht _ (fun d => hf (i,d))⟩⟩

theorem december3_algebraic_comparisons :
    algebraicComparisons printedPhysical.lists (objective ∘ printedPhysical.read) :=
  comparisons_of_leaves _ printed_valid.1 _ (fun d => objective_algebraic _ (printed_valid.2 d))

#print axioms december3_algebraic_comparisons
end
end QECC.Algebraic
