import PlanComposition
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact law of the ordered finite digits, regarded as a probability
measure on the physical parameters they decode. -/
namespace QECC.Construction
open MeasureTheory Finset
open scoped ENNReal
noncomputable section

theorem leaf_positive (ls : List GateList) (d : Digits ls) : 0 < leafWeight ls d := by
  induction ls with
  | nil => exact zero_lt_one
  | cons g t ih => exact mul_pos (g.positive _) (ih _)

theorem leaf_total (ls : List GateList) : ∑ d, leafWeight ls d = 1 := by
  induction ls with
  | nil => exact (Fintype.sum_unique (fun _ : Unit => (1:ℝ))).trans rfl
  | cons g t ih =>
    change (∑ d : Fin (g.last+1) × Digits t, g.weight d.1 * leafWeight t d.2)=1
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ih, mul_one,g.total]

def planLaw {X : Type} [MeasurableSpace X] (p : Plan X) : Measure X :=
  ∑ d, ENNReal.ofReal (leafWeight p.lists d) • Measure.dirac (p.read d)

instance {X : Type} [MeasurableSpace X] (p : Plan X) : IsProbabilityMeasure (planLaw p) := by
  constructor
  simp only [planLaw,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => (leaf_positive _ d).le),leaf_total,ENNReal.ofReal_one]

theorem integrable_on_plan {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) (f : X → ℂ) : Integrable f (planLaw p) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (a:=p.read i) (f:=f) (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem integral_plan {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) (f : X → ℂ) : (∫ x, f x ∂planLaw p) = planAvg p f := by
  rw [planLaw,integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (a:=p.read i) (f:=f) (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp [planAvg,avgC,integral_smul_measure,ENNReal.toReal_ofReal (leaf_positive _ _).le,Complex.real_smul]

theorem integral_plan_real {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) (f : X → ℝ) :
    (∫ x, f x ∂planLaw p) = listMean p.lists (f ∘ p.read) := by
  have h := integral_plan p (fun x ↦ (f x:ℂ))
  rw [integral_complex_ofReal,real_average] at h
  exact Complex.ofReal_inj.mp h
theorem ae_plan_iff {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : Plan X) (f : X→Prop) : (∀ᵐ x ∂planLaw p, f x) ↔ ∀ d, f (p.read d) := by
  rw [planLaw,ae_finsetSum_measure_iff]
  simp only [Finset.mem_univ,true_implies,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (leaf_positive _ _)).ne',
    ae_dirac_eq,Filter.eventually_pure]
#print axioms integral_plan
end
end QECC.Construction
