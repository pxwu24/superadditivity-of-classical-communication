module
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public section

namespace QECRadial
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section

/-- Jensen comparison for a fixed configuration of directions. Each summand
has two distinct radial indices, as ensured by the zero diagonal in the paper.
The coefficients can be the real parts of the complex summands with theta and
the factor 1/32 included. -/
theorem compare {Ω I E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype E] (l r : E → I) (c : E → ℝ) (R : I → Ω → ℝ)
    (different : ∀ e, l e ≠ r e) (indep : iIndepFun R μ)
    (intR : ∀ i, Integrable (R i) μ) {m : ℝ} (hm : m ≠ 0)
    (means : ∀ i, ∫ ω, R i ω ∂μ = m)
    (hint : Integrable (fun ω => exp ((∑ e, c e * (R (l e) ω * R (r e) ω)) / m^2)) μ) :
    exp (∑ e, c e) ≤ ∫ ω, exp ((∑ e, c e * (R (l e) ω * R (r e) ω)) / m^2) ∂μ := by
  let term := fun e ω => c e * (R (l e) ω * R (r e) ω)
  have hind (e : E) := indep.indepFun (different e)
  have ht (e : E) : Integrable (term e) μ :=
    ((hind e).integrable_mul (intR _) (intR _)).const_mul (c e)
  have he (e : E) : (∫ ω, term e ω ∂μ) = c e * m^2 := by
    rw [show (∫ ω, term e ω ∂μ) = c e * ∫ ω, (R (l e)*R (r e)) ω ∂μ from integral_const_mul ..,
      (hind e).integral_mul_eq_mul_integral (intR _).aestronglyMeasurable (intR _).aestronglyMeasurable,
      means, means, pow_two]
  let f := fun ω => (∑ e, term e ω) / m^2
  have hfi : Integrable f μ := (integrable_finsetSum _ (fun e _ => ht e)).div_const _
  have havg : (∫ ω, f ω ∂μ) = ∑ e, c e := by
    dsimp only [f]
    rw [integral_div, integral_finsetSum univ (fun e _ => ht e)]
    simp_rw [he, ← sum_mul]
    field_simp
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun ω => Set.mem_univ (f ω))) hfi hint
  rwa [havg] at hJ

#print axioms compare
end
end QECRadial
