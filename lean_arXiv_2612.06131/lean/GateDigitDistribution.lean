import PlanDistribution
import ColumnLawBits

namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure Set Finset QECC.ColumnLaw
open scoped ENNReal
noncomputable section

theorem signPlan_law : planLaw signPlan = fairSign := by
  apply Measure.ext_of_singleton
  intro b
  rw [planLaw,Measure.finsetSum_apply]
  change (∑ d : Fin 2 × Unit, (ENNReal.ofReal (leafWeight signPlan.lists d) • Measure.dirac (signPlan.read d)) {b}) = _
  have wt (d : Fin 2 × Unit) : leafWeight signPlan.lists d = (((1:ℕ):ℝ)+1)⁻¹ * 1 := rfl
  have rd (d : Fin 2 × Unit) : signPlan.read d = decide (d.1.val=0) := rfl
  simp only [wt,rd,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_unique]
  cases b <;> norm_num [Measure.smul_apply,Measure.dirac_apply,Pi.single_apply, fairSign,
    PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply, ENNReal.ofReal_inv_of_pos]
  all_goals rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)] <;> norm_num
def rotationDigitLaw (N j : ℕ) (h : j < 2*N+1) : Measure (Bool×Bool×ℝ) :=
  fairSign.prod (fairSign.prod (planLaw (betaPlan N j h)))

instance (N j : ℕ) (h : j < 2*N+1) : IsProbabilityMeasure (rotationDigitLaw N j h) := by
  unfold rotationDigitLaw; infer_instance

def printedFraction (N n : ℕ) (h : n ≤ 2*N+1) (j : Fin n) :=
  planLaw (betaPlan N (n-1-j.val) (by have := j.isLt; omega))

instance (N n : ℕ) (h : n≤2*N+1) (j : Fin n) : IsProbabilityMeasure (printedFraction N n h j) := by
  unfold printedFraction; infer_instance

theorem betaPlan_interval (N j : ℕ) (h : j<2*N+1) :
    ∀ᵐ z ∂planLaw (betaPlan N j h), z ∈ Icc (0:ℝ) 1 := by
  rw [ae_plan_iff]
  intro d
  change (1+Real.cos (nodeAngle (2*N+1) d.1))/2 ∈ Icc (0:ℝ) 1
  constructor <;> linarith [Real.neg_one_le_cos (nodeAngle (2*N+1) d.1), Real.cos_le_one (nodeAngle (2*N+1) d.1)]

theorem rotationDigit_interval (N j : ℕ) (h : j<2*N+1) :
    ∀ᵐ u ∂rotationDigitLaw N j h, u.2.2 ∈ Icc (0:ℝ) 1 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae (betaPlan_interval N j h))

end
end QECC.Construction