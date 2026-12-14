module
public import Construction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section

namespace QECBudget
open Finset Real QECC.Construction

noncomputable def evenSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N+1), x^(2*j) / (2*j).factorial

/-- The omitted even terms are bounded by a quarter of the odd series:
the ratio of consecutive exponential terms is x/(2j). -/
theorem truncation_lower (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hcut : 4*x ≤ 2*(N:ℝ)+2) :
    Real.exp x / 4 ≤ evenSum N x := by
  have he := (hasSum_nat_add_iff' (N+1)).2 (Real.hasSum_cosh x)
  have ho := (hasSum_nat_add_iff' N).2 (Real.hasSum_sinh x)
  have tail := hasSum_le (g := fun j : ℕ => (1/4 : ℝ) *
      (x ^ (2*(j+N)+1) / (2*(j+N)+1).factorial)) (fun j => by
    let l := 2*(j+N)+1
    have heq : 2*(j+(N+1)) = l+1 := by dsimp [l]; omega
    change x ^ (2*(j+(N+1))) / (2*(j+(N+1))).factorial ≤ 1/4 * (x^l/l.factorial)
    rw [heq, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hl : 4*x ≤ (l:ℝ)+1 := by dsimp [l]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hfac : 0 < (l.factorial : ℝ) := by positivity
    have hp := mul_le_mul_of_nonneg_left hl (pow_nonneg hx l)
    apply (div_le_iff₀ (mul_pos (by positivity) hfac)).mpr
    field_simp [hfac.ne']
    nlinarith) he (ho.mul_left (1/4 : ℝ))
  have hsmall : 0 ≤ ∑ j ∈ range N, x^(2*j+1)/(2*j+1).factorial :=
    sum_nonneg (fun i _ => by positivity)
  change cosh x - evenSum N x ≤ 1/4 * (sinh x - _) at tail
  rw [Real.cosh_eq, Real.sinh_eq] at tail
  linarith [exp_pos x, exp_pos (-x)]

theorem construction_truncation (m : ℕ) (hm : 1 ≤ m) :
    let ν := (0.287 : ℝ) * (64/9) * ((m : ℝ)-1)
    exp ν / 4 ≤ evenSum (16*m) ν := by
  apply truncation_lower
  · have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]

/-- Final numerical implication for the Haar mean after the two analytic
expectation estimates in the paper. -/
theorem haar_mean_budget {first second : ℝ}
    (h₁ : first ≤ 4000 * exp (-(0.004 : ℝ) * (2^44) + 1))
    (h₂ : second ≤ 10^6 / (2^44 : ℝ)^2 * (2^17 * (2^17-1) / 32)) :
    first + second < 2/10^12 := by
  have hA : -(0.004:ℝ)*2^44+1 < -(60 * log 2) := by linarith [Real.log_two_lt_d9]
  have hh := exp_lt_exp.mpr hA
  rw [exp_neg, show (60:ℝ)*log 2 = Real.log ((2:ℝ)^60) by rw [log_pow]; norm_num,
    exp_log (by positivity)] at hh
  have h := trace_contribution
  norm_num at hh h h₁ h₂ ⊢
  linarith

#print axioms construction_truncation
#print axioms haar_mean_budget
end QECBudget
