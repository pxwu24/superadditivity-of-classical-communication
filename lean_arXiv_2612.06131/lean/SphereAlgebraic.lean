import SphereMomentFormula
import AlgebraicNodes
import Mathlib.Tactic

noncomputable section
namespace QECSphereMoments
open Finset Set Metric MeasureTheory

/-- Exact finite rational arithmetic computing an arbitrary sphere
coordinate moment with dimension D and a list of integer exponents. -/
def momentQ {I : Type*} [Fintype I] (D : ℕ) (a : I → ℕ) : ℚ :=
  if ∀ i, Even (a i) then
    (∏ i, ladder 1 (a i/2) : ℕ) / (ladder D (∑ i,a i/2) : ℚ)
  else 0

variable {E F I J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
  [Fintype I] [Fintype J]

theorem momentQ_eq (B : OrthonormalBasis I ℝ E) (a : I → ℕ) :
    (∫ u : sphere (0:E) 1, monomial B a u.val ∂QECDetector.sphereLaw E) =
      (momentQ (Module.finrank ℝ E) a : ℝ) := by
  unfold momentQ
  split_ifs with h
  · let b (i : I) := a i / 2
    have eq : a = fun i ↦ 2*b i := by
      funext i
      obtain ⟨k,hk⟩ := h i
      dsimp [b]; omega
    calc _ = ((∏ i,ladder 1 (b i) : ℕ):ℝ)/(ladder (Module.finrank ℝ E) (∑ i,b i):ℝ) := by
               conv_lhs => rw [eq]
               exact even_sphere_moment B b
         _ = _ := by simp [b]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    rw [odd_sphere_moment B a i (Nat.not_even_iff_odd.mp hi)]
    simp

private theorem coordinate_cont (B : OrthonormalBasis I ℝ E) (a : I → ℕ) :
    Continuous (fun u : sphere (0:E) 1 ↦ monomial B a u.val) := by
  unfold monomial; fun_prop

/-- Independent auxiliary spheres can be integrated coefficient by
coefficient using only the explicit rational mixed moments. -/
theorem two_sphere_expansion {T : Type*} (s : Finset T) (c : T → ℂ)
    (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F) (a : T → I → ℕ) (b : T → J → ℕ) :
    (∫ p : sphere (0:E) 1 × sphere (0:F) 1, ∑ t ∈ s, c t *
      ((monomial B (a t) p.1.val : ℂ) * (monomial C (b t) p.2.val : ℂ))
      ∂(QECDetector.sphereLaw E).prod (QECDetector.sphereLaw F)) =
      ∑ t ∈ s, c t * ((momentQ (Module.finrank ℝ E) (a t):ℂ) * (momentQ (Module.finrank ℝ F) (b t):ℂ)) := by
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro t _
    rw [integral_const_mul,integral_prod_mul
      (fun u : sphere (0:E) 1 ↦ (monomial B (a t) u.val : ℂ))
      (fun v : sphere (0:F) 1 ↦ (monomial C (b t) v.val : ℂ)),
      integral_complex_ofReal,integral_complex_ofReal,momentQ_eq,momentQ_eq] <;> simp
  · intro t _
    have u := Complex.continuous_ofReal.comp ((coordinate_cont B (a t)).comp
      (continuous_fst : Continuous (Prod.fst : sphere (0:E) 1 × sphere (0:F) 1 → _)))
    have v := Complex.continuous_ofReal.comp ((coordinate_cont C (b t)).comp
      (continuous_snd : Continuous (Prod.snd : sphere (0:E) 1 × sphere (0:F) 1 → _)))
    exact (continuous_const.mul (u.mul v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem algebraic_two_sphere_sum {T : Type*} (s : Finset T) (c : T → ℂ)
    (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ F) (a : T → I → ℕ) (b : T → J → ℕ)
    (hc : ∀ t ∈ s, IsAlgebraic ℤ (c t)) :
    IsAlgebraic ℤ (∫ p : sphere (0:E) 1 × sphere (0:F) 1, ∑ t ∈ s, c t *
      ((monomial B (a t) p.1.val:ℂ) * (monomial C (b t) p.2.val:ℂ))
      ∂(QECDetector.sphereLaw E).prod (QECDetector.sphereLaw F)) := by
  classical
  rw [two_sphere_expansion]
  have rational (q : ℚ) : IsAlgebraic ℤ (q:ℂ) := by
    rw [Rat.cast_def,div_eq_mul_inv]
    exact (isAlgebraic_intCast _).mul (isAlgebraic_natCast _).inv
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℤ (0:ℂ))
  | @insert t s ht ih =>
    rw [sum_insert ht]
    exact ((hc t (mem_insert_self ..)).mul ((rational _).mul (rational _))).add
      (ih (fun q hq ↦ hc q (mem_insert_of_mem hq)))

end QECSphereMoments
