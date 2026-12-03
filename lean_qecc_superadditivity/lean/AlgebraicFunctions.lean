import AlgebraicEntries
import Mathlib.Algebra.MvPolynomial.Eval

namespace QECC.Algebraic
open MvPolynomial Finset
noncomputable section
variable {X V : Type*}

/-- Polynomial functions of the given coordinates with algebraic coefficients. -/
def represented (c : X → V → ℂ) : Subring (X → ℂ) where
  carrier := {f | ∃ p : MvPolynomial V (numbers ℂ), ∀ x, eval₂ (numbers ℂ).subtype (c x) p = f x}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by rintro f g ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨p+q,by simp [eval₂_add,hp,hq]⟩
  mul_mem' := by rintro f g ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨p*q,by simp [eval₂_mul,hp,hq]⟩
  neg_mem' := by rintro f ⟨p,hp⟩; exact ⟨-p,by simp [hp]⟩

theorem rep_const (c : X → V → ℂ) {z : ℂ} (h : z ∈ numbers ℂ) :
    (fun _ : X => z) ∈ represented c := ⟨C ⟨z,h⟩,by simp⟩
theorem rep_var (c : X → V → ℂ) (v : V) : (fun x => c x v) ∈ represented c :=
  ⟨MvPolynomial.X v,by simp⟩
theorem rep_sum (c : X → V → ℂ) {K : Type*} (s : Finset K) (f : K → X → ℂ)
    (h : ∀ k ∈ s,f k ∈ represented c) : (fun x => ∑ k ∈ s,f k x) ∈ represented c := by
  rw [show (fun x => ∑ k ∈ s,f k x) = ∑ k ∈ s,f k by funext x; simp]
  exact (represented c).sum_mem h
theorem rep_complex_poly (c : X → V → ℂ) {f : X → ℂ} (h : f ∈ represented c) :
    ∃ p : MvPolynomial V ℂ, (∀ d ∈ p.support, p.coeff d ∈ numbers ℂ) ∧ ∀ x,eval (c x) p=f x := by
  obtain ⟨p,hp⟩ := h
  refine ⟨MvPolynomial.map (numbers ℂ).subtype p,fun d _ => ?_,fun x => ?_⟩
  · rw [coeff_map]
    exact (p.coeff d).property
  · rw [← eval₂_eq_eval_map]
    exact hp x

end
end QECC.Algebraic
