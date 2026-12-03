import OpenWitness

noncomputable section
open QECDetector QECReal MeasureTheory
open scoped QECMean
namespace QECPaper

/-- This explicit Borel subset of the successful samples has the published
probability, and every point in it gives the actual defect and entropy gap. -/
theorem random_verified_event :
    MeasurableSet {q : ArrayQ | objective q < 1} ∧
    1 - 2/(10:ℝ)^12 < physicalLaw.real {q : ArrayQ | objective q < 1} ∧
    ∀ q : ArrayQ, objective q < 1 → successful q :=
  ⟨actual_success_sublevel.1.measurableSet, actual_success_sublevel.2⟩

#print axioms random_verified_event
end QECPaper
