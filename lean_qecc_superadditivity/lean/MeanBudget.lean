module
public import HaarBudget
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section

namespace QECMean
open MeasureTheory Real Finset

/-- Each finite even Taylor polynomial is dominated by the full cosh,
for positive and negative arguments alike. -/
theorem evenSum_le_cosh (N : ℕ) (u : ℝ) : QECBudget.evenSum N u ≤ cosh u :=
  sum_le_hasSum _ (fun j _ ↦ div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity)) (Real.hasSum_cosh u)

theorem expected_truncation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (z : Ω → ℝ) {B : ℝ} (hmeas : Measurable z)
    (hp : Integrable (fun q ↦ exp (z q)) μ) (hn : Integrable (fun q ↦ exp (-z q)) μ)
    (hpos : (∫ q, exp (z q) ∂μ) ≤ B) (hneg : (∫ q, exp (-z q) ∂μ) ≤ B) :
    (∫ q, QECBudget.evenSum N (z q) ∂μ) ≤ B := by
  have hle (q) : QECBudget.evenSum N (z q) ≤ (exp (z q)+exp (-(z q)))/2 := by
    simpa [Real.cosh_eq] using evenSum_le_cosh N (z q)
  have hc := (hp.add hn).div_const 2
  have hi : Integrable (fun q ↦ QECBudget.evenSum N (z q)) μ := by
    apply hc.mono'
    · unfold QECBudget.evenSum; fun_prop
    · exact Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ QECBudget.evenSum N (z q) from
          sum_nonneg fun j _ ↦ div_nonneg (Even.pow_nonneg (even_two_mul _) _) (by positivity))]
        exact hle q
  have h := integral_mono hi hc hle
  change (∫ q, QECBudget.evenSum N (z q) ∂μ) ≤ ∫ q, (exp (z q)+exp (-(z q)))/2 ∂μ at h
  rw [integral_div, integral_add hp hn] at h
  linarith

/-- All dimensional constants in the expectation of the first term, including
the denominator consisting of the finite polynomial evaluated at 0.287. -/
theorem first_term_bound {m k : ℕ} (hm : 1 ≤ m) (hk : (k:ℝ)^2=(m:ℝ)/1024)
    (p a : ℝ)
    (hp : exp (0.287 * (64/9) * ((m:ℝ)-1)) / 4 ≤ p)
    (ha : a ≤ exp (32 * (m:ℝ) * (-log (1-2/9)-2/9))) :
    1000 * (3:ℝ)^(m-1) * 1001^(k^2)/p * a ≤ 4000 * exp (-0.004*(m:ℝ)+1) := by
  have hpp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h0 : 0 ≤ (m:ℝ) := by positivity
  have h3 := Real.log_three_gt_d9
  have hnum := QECC.Construction.haar_exponent_margin
  have hlog := QECC.Construction.log_covering_lt
  have le₁ := mul_le_mul_of_nonneg_right hnum.le h0
  have le₂ := mul_le_mul_of_nonneg_right hlog.le (sq_nonneg (k:ℝ))
  rw [hk] at le₂
  have he : ((m:ℝ)-1)*log 3 + (k:ℝ)^2*log 1001 +
        32*m*(-log (1-2/9)-2/9) - 0.287*(64/9)*(m-1) ≤ -0.004*m+1 := by
    rw [hk]
    linarith
  let c := 1000 * (3:ℝ)^(m-1) * 1001^(k^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ c/p * exp (32*(m:ℝ)*(-log (1-2/9)-2/9)) :=
      mul_le_mul_of_nonneg_left ha (div_nonneg hc hpp.le)
    _ ≤ c/(exp (0.287*(64/9)*((m:ℝ)-1))/4) * exp (32*(m:ℝ)*(-log (1-2/9)-2/9)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc (by positivity) hp) (exp_pos _).le
    _ = 4000 * exp (((m:ℝ)-1)*log 3 + (k:ℝ)^2*log 1001 +
        32*m*(-log (1-2/9)-2/9) - 0.287*(64/9)*(m-1)) := by
      simp only [Real.exp_sub, Real.exp_add]
      rw [← show (↑(m-1) : ℝ) = (m:ℝ)-1 by rw [Nat.cast_sub hm]; norm_num,
        ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3),
        Real.exp_log (by norm_num : (0:ℝ)<1001)]
      dsimp [c]; ring
    _ ≤ _ := by gcongr

#print axioms first_term_bound
end QECMean

