module
public import HaarTrace
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace QECHaarTrace
open MeasureTheory ProbabilityTheory Finset
noncomputable section

/-- Relative matrices formed from two independent Haar draws have precisely
the same trace moments as one Haar draw. The integrals are already iterated. -/
theorem relative_trace_moments (b : ℕ) [MeasurableSpace (GroupU b)] [BorelSpace (GroupU b)]
    [MeasurableMul (GroupU b)] (μ : Measure (GroupU b)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ A : GroupU b, ∫ B : GroupU b, ((A⁻¹ * B : GroupU b) : Mat b).trace ∂μ ∂μ) = 0 ∧
    (∫ A : GroupU b, ∫ B : GroupU b, moment ((A⁻¹ * B : GroupU b) : Mat b) ∂μ ∂μ) = 1 := by
  have hm := haar_trace_moments b μ
  have step (f : GroupU b → ℂ) (A : GroupU b) : (∫ B, f (A⁻¹*B) ∂μ) = ∫ B, f B ∂μ :=
    integral_mul_left_eq_self f _
  have h₁ (A : GroupU b) := step (fun B => (B : Mat b).trace) A
  have h₂ (A : GroupU b) := step (fun B => moment (B : Mat b)) A
  simp_rw [h₁, h₂, hm.1, hm.2]
  simp

/-- Averages over the 32 control strings have second absolute moment 1/32
whenever the trace variables are independent with the Haar trace moments. -/
theorem trace_average_32 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin 32 → Ω → ℂ) (ind : iIndepFun X μ)
    (intX : ∀ a, Integrable (X a) μ)
    (intStar : ∀ a, Integrable (fun ω => star (X a ω)) μ)
    (intSq : ∀ a, Integrable (fun ω => X a ω * star (X a ω)) μ)
    (center : ∀ a, ∫ ω, X a ω ∂μ = 0)
    (unit : ∀ a, ∫ ω, X a ω * star (X a ω) ∂μ = 1) :
    (∫ ω, (∑ a, X a ω)/32 * star ((∑ a, X a ω)/32) ∂μ) = 1/32 := by
  let term := fun a b ω => X a ω * star (X b ω)
  have indep (a b : Fin 32) (hab : a ≠ b) :
      IndepFun (X a) (fun ω => star (X b ω)) μ := by
    exact (ind.indepFun hab).comp measurable_id (by fun_prop : Measurable (star : ℂ → ℂ))
  have integrable (a b) : Integrable (term a b) μ := by
    by_cases h : a=b
    · subst b; exact intSq a
    · exact (indep a b h).integrable_mul (intX a) (intStar b)
  have entry (a b) : (∫ ω, term a b ω ∂μ) = if a=b then 1 else 0 := by
    by_cases h : a=b
    · subst b; simpa [term] using unit a
    · have ht := (indep a b h).integral_mul_eq_mul_integral (intX a).aestronglyMeasurable
        (intStar b).aestronglyMeasurable
      simpa [Pi.mul_apply, h, term, center] using ht
  have algebra (ω : Ω) : (∑ a, X a ω)/32 * star ((∑ a, X a ω)/32) =
      (1/1024:ℂ) * ∑ a, ∑ b, term a b ω := by
    simp only [term, ← Finset.mul_sum, ← Finset.sum_mul, star_div₀, star_sum, star_ofNat]
    ring
  simp_rw [algebra]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => integrable a b)]
  simp_rw [integral_finsetSum _ (fun b _ => integrable _ b), entry]
  norm_num

#print axioms trace_average_32
end
end QECHaarTrace
