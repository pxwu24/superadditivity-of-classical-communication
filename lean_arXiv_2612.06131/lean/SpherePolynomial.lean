import SphereAlgebraic
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
namespace QECSphereMoments
open Finset Set Metric MeasureTheory
variable {E F I J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
  [Fintype I] [Fintype J]

def auxCoordinates (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F)
    (p : sphere (0:E) 1 × sphere (0:F) 1) : I ⊕ J → ℂ :=
  Sum.elim (fun i ↦ (B.repr p.1.val i : ℂ)) (fun j ↦ (C.repr p.2.val j : ℂ))

private theorem eval_aux (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F)
    (P : MvPolynomial (I ⊕ J) ℂ) (p : sphere (0:E) 1 × sphere (0:F) 1) :
    MvPolynomial.eval (auxCoordinates B C p) P = ∑ d ∈ P.support, P.coeff d *
      ((monomial B (fun i ↦ d (.inl i)) p.1.val : ℂ) *
       (monomial C (fun j ↦ d (.inr j)) p.2.val : ℂ)) := by
  rw [MvPolynomial.eval_eq']
  apply sum_congr rfl
  intro d _
  rw [Fintype.prod_sum_type]
  simp [auxCoordinates,monomial]

theorem integral_eval_exact (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F)
    (P : MvPolynomial (I ⊕ J) ℂ) :
    (∫ p, MvPolynomial.eval (auxCoordinates B C p) P
      ∂(QECDetector.sphereLaw E).prod (QECDetector.sphereLaw F)) =
      ∑ d ∈ P.support, P.coeff d *
        ((momentQ (Module.finrank ℝ E) (fun i ↦ d (Sum.inl i)) : ℂ) *
         (momentQ (Module.finrank ℝ F) (fun j ↦ d (Sum.inr j)) : ℂ)) := by
  simp_rw [eval_aux]
  exact two_sphere_expansion _ _ B C _ _

theorem algebraic_integral_eval (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F)
    (P : MvPolynomial (I ⊕ J) ℂ) (hP : ∀ d ∈ P.support, IsAlgebraic ℤ (P.coeff d)) :
    IsAlgebraic ℤ (∫ p, MvPolynomial.eval (auxCoordinates B C p) P
      ∂(QECDetector.sphereLaw E).prod (QECDetector.sphereLaw F)) := by
  simp_rw [eval_aux]
  exact algebraic_two_sphere_sum _ _ B C _ _ hP

#print axioms algebraic_integral_eval
end QECSphereMoments
