import GateDigitFormula
import GateSignsIntegral
import PlanDistribution

noncomputable section
namespace QECC.Construction
open MeasureTheory Finset

theorem integral_phasePlan (N : ℕ) (f : ℝ → ℂ) :
    (∫ θ, f θ ∂planLaw (phasePlan N)) = phaseAverage (2*N+1) f :=
  (integral_plan _ _).trans (planAvg_phasePlan N f)

theorem integral_betaPlan (N j : ℕ) (hj : j<2*N+1) (f : ℝ → ℂ) :
    (∫ z, f z ∂planLaw (betaPlan N j hj)) =
      ∑ v ∈ range (2*N+1), (betaWeight N (2*N+1) j v : ℂ)*f (betaNode (2*N+1) v) :=
  (integral_plan _ _).trans (planAvg_betaPlan N j hj f)

end QECC.Construction
