import ListsProduct
import GateQuadrature

/-! Full product cubature for a polynomial in the two entries of every
gate. The degree condition counts the combined cosine and sine powers
or the combined phase and conjugate phase powers at each site. -/
namespace QECC.Construction
open MeasureTheory MvPolynomial Finset
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {X F : J → Type*}
  [∀ j, Fintype (F j)] [∀ j, MeasurableSpace (X j)]

def features (entry : ∀ j, X j → Bool → ℂ) (x : ∀ j,X j) : J × Bool → ℂ :=
  fun s => entry s.1 (x s.1) s.2

theorem eval_by_gates (p : MvPolynomial (J×Bool) ℂ) (entry : ∀ j, X j → Bool → ℂ) (x : ∀ j,X j) :
    eval (features entry x) p = ∑ d ∈ p.support, p.coeff d *
      ∏ j, (entry j (x j) false) ^ d (j,false) * (entry j (x j) true) ^ d (j,true) := by
  rw [MvPolynomial.eval_eq']
  apply sum_congr rfl
  intro d _
  congr 1
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j _
  simp [features,Fintype.prod_bool,mul_comm]

theorem gate_polynomial_cubature (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    (node : ∀ j, F j → X j) (weight : ∀ j, F j → ℝ) (entry : ∀ j, X j → Bool → ℂ)
    (p : MvPolynomial (J×Bool) ℂ) (D : ℕ)
    (deg : ∀ d ∈ p.support, ∀ j, d (j,false) + d (j,true) ≤ D)
    (intg : ∀ j a b, a+b≤D → Integrable (fun x => (entry j x false)^a*(entry j x true)^b) (μ j))
    (mom : ∀ j a b, a+b≤D →
      (∑ u, (weight j u:ℂ) * ((entry j (node j u) false)^a*(entry j (node j u) true)^b)) =
      ∫ x, (entry j x false)^a * (entry j x true)^b ∂μ j) :
    (∑ u : ∀ j,F j, (∏ j,(weight j (u j):ℂ)) * eval (features entry (fun j => node j (u j))) p) =
    ∫ x : ∀ j,X j, eval (features entry x) p ∂Measure.pi μ := by
  simp_rw [eval_by_gates]
  exact joint_list_exact μ node weight p.support p.coeff
    (fun d j x => (entry j x false)^d (j,false)*(entry j x true)^d (j,true))
    (fun d hd j => intg _ _ _ (deg d hd j)) (fun d hd j => mom _ _ _ (deg d hd j))

#print axioms gate_polynomial_cubature
end
end QECC.Construction
