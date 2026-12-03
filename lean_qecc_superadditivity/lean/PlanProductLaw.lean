import PlanDistribution
import Mathlib.MeasureTheory.Constructions.Pi

namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure Set Finset
open scoped ENNReal
noncomputable section

theorem planLaw_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Plan X) (f : X→Y) (hf : Measurable f) :
    (planLaw p).map f = planLaw (mapPlan p f) := by
  ext s hs
  rw [Measure.map_apply hf hs]
  simp only [planLaw,mapPlan,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ hs,Measure.dirac_apply' _ (hf hs),Function.comp_apply] <;> rfl

theorem planLaw_pure {X : Type} [MeasurableSpace X] (x : X) :
    planLaw (purePlan x) = Measure.dirac x := by
  change (∑ _ : Unit, ENNReal.ofReal 1 • Measure.dirac x) = _
  rw [Fintype.sum_unique,ENNReal.ofReal_one,one_smul]

private theorem planProb {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) {s : Set X} (hs : MeasurableSet s) :
    ((planLaw p).real s : ℂ) = planAvg p (s.indicator (fun _ ↦ (1:ℂ))) := by
  rw [← integral_plan, integral_indicator_const _ hs]
  simp [Complex.real_smul]

theorem planLaw_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (p : Plan X) (q : Plan Y) :
    planLaw (pairPlan p q) = (planLaw p).prod (planLaw q) := by
  apply Eq.symm
  apply Measure.prod_eq
  intro s t hs ht
  let a := s.indicator (fun _ ↦ (1:ℂ))
  let b := t.indicator (fun _ ↦ (1:ℂ))
  have f (x : X) (y : Y) : (s×ˢt).indicator (fun _ ↦ (1:ℂ)) (x,y) = a x * b y := by
    by_cases hx : x∈s <;> by_cases hy : y∈t <;> simp [a,b,hx,hy]
  have eq : planAvg (pairPlan p q) ((s×ˢt).indicator (fun _ ↦ (1:ℂ))) = planAvg p a * planAvg q b := by
    rw [pair_average]; simp_rw [f]
    unfold planAvg avgC
    simp only [Function.comp_apply,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; ring
  rw [← planProb _ (hs.prod ht), ← planProb _ hs, ← planProb _ ht] at eq
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  simpa only [← Complex.ofReal_mul,Complex.ofReal_inj,measureReal_def] using eq

private theorem prependPlan {X : Type} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n+1)→Measure X) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun p : X × (Fin n → X) ↦ Fin.cons p.1 p.2)
      ((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm _
  rw [show (fun j : Fin n ↦ μ ((0 : Fin (n+1)).succAbove j))=(fun j ↦ μ j.succ) by simp] at h
  apply h.congr
  · apply measurable_pi_iff.mpr
    exact fun i ↦ Fin.cases (by simpa using (measurable_fst : Measurable (Prod.fst : X × (Fin n → X) → _)))
      (fun j ↦ by simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : X × (Fin n → X) → _))) i
  · exact Filter.Eventually.of_forall fun p ↦ Fin.insertNth_zero' p.1 p.2

theorem planLaw_tab {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] (n : ℕ)
    (p : Fin n → Plan X) : planLaw (tabPlan n p) = Measure.pi (fun i ↦ planLaw (p i)) := by
  induction n with
  | zero => exact (planLaw_pure _).trans (Measure.pi_of_empty _ Fin.elim0).symm
  | succ n ih =>
    have h := prependPlan (fun i ↦ planLaw (p i))
    rw [tabPlan, ← planLaw_map _ _ h.measurable,planLaw_pair,ih]
    exact h.map_eq

/-- Exactly the decoded leaves have positive singleton probability. -/
theorem planLaw_atom_iff {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) (x : X) : 0 < planLaw p {x} ↔ x ∈ Set.range p.read := by
  classical
  have e : planLaw p {x} = 0 ↔ ∀ᵐ y ∂planLaw p, y ≠ x := by
    rw [ae_iff]; simp
  rw [← not_iff_not,not_lt,nonpos_iff_eq_zero,e,ae_plan_iff]
  simp [Set.mem_range]
#print axioms planLaw_tab
end
end QECC.Construction