module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QECC.Construction
open Finset Real

private theorem neg_log_tail {s : ℝ} (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦ s^(n+2) / ((n : ℝ)+2)) (-log (1-s) - s) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_pow_div_log_of_abs_lt_one hs)
  simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h

/-- A scalar version of the estimate for the logarithm of the Gaussian
determinant. It includes negative eigenvalues. -/
theorem spectral_log_majorant {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : |x| ≤ 1) :
    -log (1-t*x) - t*x ≤ x^2 * (-log (1-t) - t) := by
  have ha : |t*x| < 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hx).trans_lt ht'
  apply hasSum_le _ (neg_log_tail ha) ((neg_log_tail (by rwa [abs_of_nonneg ht])).mul_left (x^2))
  intro n
  have hp : x^n ≤ 1 := (le_abs_self _).trans (by
    rw [← pow_abs]
    exact pow_le_one₀ (abs_nonneg _) hx)
  have hpow : x^(n+2) ≤ x^2 := by
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) hp
  rw [mul_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (pow_nonneg ht (n+2))

/-- The spectrum of a traceless Hermitian matrix of squared Hilbert–Schmidt
norm at most one satisfies the exponent bound in the Haar-mean proof. The
Gaussian integral that produces the determinant is a separate manuscript step. -/
theorem traceless_logdet_bound {ι : Type*} [Fintype ι] (e : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) (htrace : ∑ i, e i = 0)
    (hfrob : ∑ i, (e i)^2 ≤ 1) :
    (∑ i, -log (1-t*e i)) ≤ -log (1-t) - t := by
  have hnon : 0 ≤ -log (1-t) - t := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1-t)]
  have he (i : ι) : |e i| ≤ 1 := by
    have hs : (e i)^2 ≤ 1 :=
      (single_le_sum (fun j _ ↦ sq_nonneg (e j)) (mem_univ i)).trans hfrob
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (e i-1), sq_nonneg (e i+1)]
  have hh := sum_le_sum (s := univ) (fun i _ ↦ spectral_log_majorant ht ht' (he i))
  rw [sum_sub_distrib, ← mul_sum, htrace, mul_zero, sub_zero, ← sum_mul] at hh
  exact hh.trans (mul_le_of_le_one_left hnon hfrob)

end QECC.Construction
