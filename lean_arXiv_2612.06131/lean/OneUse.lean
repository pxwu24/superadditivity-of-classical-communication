module
public import Sharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public section

namespace QECSpectrum
open Real Finset

/-- Entropy dominates the negative log of any positive upper bound for purity. -/
theorem entropy_of_purity {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {t : ℝ} (ht : 0 < t)
    (h₂ : ∑ i, (p i)^2 ≤ t) : -log t ≤ ∑ i, negMulLog (p i) := by
  have pointwise (i : ι) :
      p i * (log (p i) - log t) ≤ (p i)^2 / t - p i := by
    rcases (hp i).eq_or_lt with hz | hpos
    · simp [← hz]
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hpos ht)) hpos.le
    rw [log_div hpos.ne' ht.ne'] at h
    calc _ ≤ p i * (p i / t - 1) := h
         _ = _ := by ring
  have h := sum_le_sum (s := univ) (fun i _ => pointwise i)
  simp_rw [mul_sub] at h
  rw [sum_sub_distrib, ← sum_mul, h1, one_mul, sum_sub_distrib, ← sum_div_const, h1] at h
  have hrat := (div_le_one ht).mpr h₂
  simp only [negMulLog, neg_mul, sum_neg_distrib]
  linarith

/-- Spectrum (1+zᵢ)/k of a normalized Gram matrix, with zero eigenvalues allowed. -/
theorem entropy_identity {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ)
    (hz : ∑ i, z i = 0) :
    (∑ i, negMulLog ((1+z i) / Fintype.card ι)) =
      log (Fintype.card ι) - (∑ i, g (z i)) / Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hsum : ∑ i, (1+z i) = k := by simp [sum_add_distrib, hz, k]
  have hp (i : ι) : negMulLog ((1+z i)/k) =
      ((1+z i)*log k - (g (z i)+z i))/k := by
    by_cases h : 1+z i = 0
    · simp [g, h]
    · rw [negMulLog, log_div h hk.ne']
      unfold g
      ring
  change (∑ i, negMulLog ((1+z i)/k)) = _
  simp_rw [hp]
  rw [← sum_div_const, sum_sub_distrib, ← sum_mul, hsum, sum_add_distrib, hz, add_zero]
  change (k * log k - _) / k = log k - _ / k
  field_simp

theorem sharp_one_use_spectrum {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (hz : ∑ i, z i = 0) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hdev : ∑ i, (z i)^2 ≤ c^2) :
    log (Fintype.card ι) - g (-c) / Fintype.card ι ≤
      ∑ i, negMulLog ((1+z i) / Fintype.card ι) := by
  rw [entropy_identity z hz]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (sum_g_le_loss z hc hc1 hdev)
    (Nat.cast_nonneg _)) _

theorem purity_one_use_spectrum {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (hpos : ∀ i, 0 ≤ 1+z i) (hz : ∑ i, z i = 0)
    {C : ℝ} (hdev : ∑ i, (z i)^2 ≤ C^2) :
    log (Fintype.card ι) - log (1 + C^2 / Fintype.card ι) ≤
      ∑ i, negMulLog ((1+z i) / Fintype.card ι) := by
  let k : ℝ := Fintype.card ι
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hp : ∑ i, (1+z i)/k = 1 := by
    rw [← sum_div_const, sum_add_distrib, hz, add_zero]
    simp [k, Fintype.card_ne_zero]
  have hsq (i : ι) : ((1+z i)/k)^2 = (1+2*z i+(z i)^2)/k^2 := by ring
  have hsum : ∑ i, ((1+z i)/k)^2 ≤ (k+C^2)/k^2 := by
    simp_rw [hsq]
    rw [← sum_div_const, sum_add_distrib, sum_add_distrib, ← mul_sum, hz]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact div_le_div_of_nonneg_right (add_le_add_right hdev _) (sq_nonneg k)
  have htop : 0 < 1 + C^2 / k := by positivity
  have h := entropy_of_purity (fun i => (1+z i)/k)
    (fun i => div_nonneg (hpos i) hk.le) hp (by positivity) hsum
  rw [show (k+C^2)/k^2 = (1 + C^2/k)/k by field_simp, log_div htop.ne' hk.ne'] at h
  simpa [k, neg_sub] using h

#print axioms sharp_one_use_spectrum
#print axioms purity_one_use_spectrum
end QECSpectrum
