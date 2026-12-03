import ConstructionPolynomial
import ListsMoments

/-! The scalar quadrature rules lifted to evaluating arbitrary complex
two-coordinate gate polynomials. Real rotation entries and complex phases
share the same formal polynomial type. -/
namespace QECC.Construction
open MvPolynomial Finset MeasureTheory Complex
open scoped BigOperators
noncomputable section

def localValues (a b : ℂ) (i : Bool) : ℂ := if i then b else a

theorem power_budget (p : MvPolynomial Bool ℂ) (d : Bool →₀ ℕ) (hd : d ∈ p.support) :
    d false + d true ≤ p.totalDegree := by
  have h := le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool, add_comm] at h

theorem eval_two_variables (p : MvPolynomial Bool ℂ) (a b : ℂ) :
    eval (localValues a b) p = ∑ d ∈ p.support, p.coeff d * (a^d false * b^d true) := by
  simp only [MvPolynomial.eval_eq',Fintype.prod_bool,localValues,if_true,if_false]
  apply sum_congr rfl
  intro d _
  simp [mul_comm]

/-- It suffices to match the explicitly bounded mixed powers. This
version applies directly to general physical scalar probability laws. -/
theorem local_polynomial_exact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Bool → ℂ) (g : Y → Bool → ℂ)
    (D : ℕ) (p : MvPolynomial Bool ℂ) (hp : p.totalDegree ≤ D)
    (fi : ∀ a b, a+b ≤ D → Integrable (fun x => (f x false)^a * (f x true)^b) μ)
    (gi : ∀ a b, a+b ≤ D → Integrable (fun y => (g y false)^a * (g y true)^b) ν)
    (moments : ∀ a b, a+b ≤ D →
      (∫ x, (f x false)^a * (f x true)^b ∂μ) = ∫ y, (g y false)^a * (g y true)^b ∂ν) :
    (∫ x, eval (f x) p ∂μ) = ∫ y, eval (g y) p ∂ν := by
  have expand (z : Bool → ℂ) : eval z p = ∑ d ∈ p.support, p.coeff d * (z false^d false * z true^d true) := by
    have he : localValues (z false) (z true) = z := by funext b; cases b <;> rfl
    exact he ▸ eval_two_variables p (z false) (z true)
  simp_rw [expand]
  rw [integral_finsetSum _ (fun d hd => (fi _ _ ((power_budget p d hd).trans hp)).const_mul (p.coeff d)),
    integral_finsetSum _ (fun d hd => (gi _ _ ((power_budget p d hd).trans hp)).const_mul (p.coeff d))]
  apply sum_congr rfl
  intro d hd
  rw [integral_const_mul,integral_const_mul,moments _ _ ((power_budget p d hd).trans hp)]

theorem polynomial_rotation_moments (p : MvPolynomial Bool ℂ) {N M D : ℕ} (hM : M=2*N+1)
    (j : ℕ) (hp : p.totalDegree ≤ D) (budget : D/2+j < M) :
    (∑ d ∈ p.support, p.coeff d * (rotationNodeMoment N M j (d false) (d true):ℂ)) =
      ∑ d ∈ p.support, p.coeff d * (rotationIntervalMoment j (d false) (d true):ℂ) := by
  apply sum_congr rfl
  intro d hd
  rw [rotation_component hM _ _ _ D ((power_budget p d hd).trans hp) budget]

theorem polynomial_phase_moments (p : MvPolynomial Bool ℂ) {M : ℕ} (hp : p.totalDegree < M) :
    (∑ d ∈ p.support, p.coeff d * phaseNodeMoment M ((d false:ℤ)-d true)) =
      ∑ d ∈ p.support, p.coeff d * phaseIntervalMoment ((d false:ℤ)-d true) := by
  apply sum_congr rfl
  intro d hd
  have h := (power_budget p d hd).trans_lt hp
  rw [phase_component (by omega : 0<M) _ (by omega)]

#print axioms local_polynomial_exact
end
end QECC.Construction
