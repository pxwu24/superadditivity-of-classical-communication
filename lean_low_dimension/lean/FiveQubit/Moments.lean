import FiveQubit.MomentDefs
import FiveQubit.State
import FiveQubit.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace FiveQubit.Moments
noncomputable section
open Matrix Finset Unitary
open scoped ComplexOrder
variable {I : Type} [Fintype I]

private def tupleEquiv (I : Type) : (I × I × I × I × I) ≃ (Fin 5 → I) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2]
  invFun u := (u 0,u 1,u 2,u 3,u 4)
  left_inv p := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private theorem sum_five (f : (Fin 5 → I) → ℂ) :
    ∑ u, f u = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f ![a,b,c,d,e] := by
  rw [← Equiv.sum_comp (tupleEquiv I) f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem contraction (M : Matrix I I ℂ) (π : Fin 5 → Fin 5) :
    permTrace M π = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      M a (![a,b,c,d,e] (π 0)) * (M b (![a,b,c,d,e] (π 1)) *
      (M c (![a,b,c,d,e] (π 2)) * (M d (![a,b,c,d,e] (π 3)) *
       M e (![a,b,c,d,e] (π 4))))) := by
  rw [permTrace, sum_five]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

variable [DecidableEq I]

theorem trace_power (ρ : State I) (k : ℕ) :
    (ρ.mat ^ k).trace = ((∑ i, ρ.eig i ^ k : ℝ) : ℂ) := by
  have hd (d : I → ℂ) : (diagonal d)^k = diagonal (fun i => d i ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, diagonal_mul_diagonal]; simp only [pow_succ]
  conv_lhs =>
    rw [ρ.psd.isHermitian.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self, Matrix.one_mul]
  rw [hd, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum,
    Complex.ofReal_pow, State.eig]

private theorem t2 (M : Matrix I I ℂ) :
    (M^2).trace = ∑ a, ∑ b, M a b * M b a := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem t3 (M : Matrix I I ℂ) :
    (M^3).trace = ∑ a, ∑ b, ∑ c, M a b * (M b c * M c a) := by
  rw [show M^3 = M*(M*M) by rw [pow_succ', sq]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_sum]

private theorem t4 (M : Matrix I I ℂ) :
    (M^4).trace = ∑ a, ∑ b, ∑ c, ∑ d, M a b * (M b c * (M c d * M d a)) := by
  rw [show M^4 = M*(M*(M*M)) by rw [pow_succ', pow_succ', sq]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_sum]

private theorem t5 (M : Matrix I I ℂ) :
    (M^5).trace = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, M a b * (M b c * (M c d * (M d e * M e a))) := by
  rw [show M^5 = M*(M*(M*(M*M))) by rw [pow_succ', pow_succ', pow_succ', sq]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_sum]

theorem pair (M : Matrix I I ℂ) :
    permTrace M ![1,0,2,3,4] = (M^2).trace * (M.trace * (M.trace * M.trace)) := by
  rw [contraction, t2]
  simp only [Matrix.trace, Matrix.diag_apply, sum_mul]
  simp only [mul_sum, mul_assoc]
  rfl

theorem triple (M : Matrix I I ℂ) :
    permTrace M ![1,2,0,3,4] = (M^3).trace * (M.trace * M.trace) := by
  rw [contraction, t3]
  simp only [Matrix.trace, Matrix.diag_apply, sum_mul]
  simp only [mul_sum, mul_assoc]
  rfl

theorem quadruple (M : Matrix I I ℂ) :
    permTrace M ![1,2,3,0,4] = (M^4).trace * M.trace := by
  rw [contraction, t4]
  simp only [Matrix.trace, Matrix.diag_apply, sum_mul]
  simp only [mul_sum, mul_assoc]
  rfl

theorem two_pairs (M : Matrix I I ℂ) :
    permTrace M ![1,0,3,2,4] = (M^2).trace * ((M^2).trace * M.trace) := by
  rw [contraction, t2]
  simp only [Matrix.trace, Matrix.diag_apply, sum_mul]
  simp only [mul_sum, mul_assoc]
  rfl

theorem quintuple (M : Matrix I I ℂ) :
    permTrace M ![1,2,3,4,0] = (M^5).trace := by
  rw [contraction, t5]
  rfl

theorem triple_pair (M : Matrix I I ℂ) :
    permTrace M ![1,2,0,4,3] = (M^3).trace * (M^2).trace := by
  rw [contraction, t3, t2]
  simp only [sum_mul]
  simp only [mul_sum, mul_assoc]
  rfl

theorem lift_eq (ρ : State I) :
    lift ρ.mat = (Simplex.moment ρ.eig : ℂ) := by
  unfold lift Simplex.moment
  rw [pair, triple, quadruple, two_pairs, quintuple, triple_pair, ρ.tr_one]
  simp only [mul_one, trace_power]
  push_cast
  ring

end
end FiveQubit.Moments

