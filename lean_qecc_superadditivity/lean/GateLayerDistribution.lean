import PlanProductLaw
import GatePhysicalDistribution
import GateDigitDistribution

namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure Set Finset QECC.ColumnLaw
open scoped ENNReal
noncomputable section

/-- Product law of the decoded grid at the current recursion level. -/
theorem layer_plan_product (N n : ℕ) (h : n ≤ 2*N+1) :
    planLaw (layerPlan N n h) =
      ((Measure.pi fun _ : Fin n ↦ fairSign).prod (Measure.pi fun _ : Fin n ↦ fairSign)).prod
        ((Measure.pi (printedFraction N n h)).prod (Measure.pi fun _ : Fin (n+1) ↦ planLaw (phasePlan N))) := by
  let p := Measure.pi fun _ : Fin (n+1) ↦ planLaw (phasePlan N)
  have rel := printed_layer_law n fairSign (printedFraction N n h) p
  unfold layerPlan
  rw [← planLaw_map _ _ rel.measurable,planLaw_pair,planLaw_pair,planLaw_tab,planLaw_tab,planLaw_tab]
  simp only [planLaw_pair,signPlan_law]
  exact rel.map_eq

/-- Independent signed fractions and independent phases, in the coordinate
layout used by the rotation- and phase-section quadrature theorems. -/
theorem layer_plan_grouped (N n : ℕ) (h : n ≤ 2*N+1) :
    MeasurePreserving (rotationLayerParams n)
      ((Measure.pi fun j : Fin n ↦ rotationDigitLaw N (n-1-j.val) (by have := j.isLt; omega)).prod
        (Measure.pi fun _ : Fin (n+1) ↦ planLaw (phasePlan N))) (planLaw (layerPlan N n h)) := by
  rw [layer_plan_product]
  exact grouped_layer_law n fairSign (printedFraction N n h) _

/-- Every leaf of the ordered layer plan supplies a valid squared cosine,
so the square-root gate parameters lie in their physical domains. -/
theorem layer_node_interval (N n : ℕ) (h : n ≤ 2*N+1) (d : Digits (layerPlan N n h).lists)
    (i : Fin n) : ((layerPlan N n h).read d).2.1 i ∈ Icc (0:ℝ) 1 := by
  apply (ae_plan_iff (layerPlan N n h) (fun u ↦ u.2.1 i ∈ Icc (0:ℝ) 1)).mp _ d
  rw [layer_plan_product]
  have he := (measurePreserving_eval (printedFraction N n h) i).quasiMeasurePreserving.ae
    (betaPlan_interval N (n-1-i.val) (by have := i.isLt; omega))
  exact quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_fst.ae he)
#print axioms layer_plan_grouped
#print axioms layer_physical_grouped
end
end QECC.Construction