import GateLocalRules
import PlanComposition

import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open MeasureTheory Finset Real QECC.ColumnLaw

theorem planAvg_one_digit {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (g : GateList) (read : Fin (g.last+1) → X) (f : X → ℂ) :
    planAvg (mapPlan (digitPlan g) read) f =
      ∑ v, (g.weight v:ℂ)*f (read v) := by
  change avgC [g] (fun d => f (read d.1)) = _
  rw [avgC_cons]
  simp only [avgC_nil]

theorem planAvg_phasePlan (N : ℕ) (f : ℝ → ℂ) :
    planAvg (phasePlan N) f = phaseAverage (2*N+1) f := by
  unfold phasePlan
  rw [planAvg_one_digit]
  unfold phaseAverage phaseDigit uniformList
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun v : ℕ => f (2*π*(v:ℝ)/(2*(N:ℝ)+1))) (2*N+1)]
  simp [div_eq_mul_inv,mul_comm]

theorem planAvg_betaPlan (N j : ℕ) (hj : j<2*N+1) (f : ℝ → ℂ) :
    planAvg (betaPlan N j hj) f =
      ∑ v ∈ range (2*N+1), (betaWeight N (2*N+1) j v : ℂ)*f (betaNode (2*N+1) v) := by
  unfold betaPlan
  rw [planAvg_one_digit]
  exact Fin.sum_univ_eq_sum_range (fun v => (betaWeight N (2*N+1) j v : ℂ)*f (betaNode (2*N+1) v)) _

end QECC.Construction
