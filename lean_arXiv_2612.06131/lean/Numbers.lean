module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Numerical certificates using natural logarithms and rational error bounds. -/
namespace QECNumbers
open Real Finset

noncomputable def loss (c : ℝ) : ℝ := c + (1 - c) * log (1 - c)
noncomputable def binaryD (r b : ℝ) : ℝ :=
  r * log (r / b) + (1-r) * log ((1-r) / (1-b))

/-- The rate bounds and the necessary/sufficient thresholds in the Letter.
The endpoint r=1 is included using 0 log 0 = 0. -/
theorem rate_bounds {r k : ℝ} (hk : 1 < k) (hr : 1/k ≤ r) (hr1 : r ≤ 1) :
    r * (log (k*r)-1) ≤ binaryD r (1/k) ∧ binaryD r (1/k) ≤ r * log (k*r) := by
  have hk' := lt_trans zero_lt_one hk
  have hb : 0 < 1/k := by positivity
  have hd : 0 < 1-1/k := sub_pos.mpr ((div_lt_one hk').mpr hk)
  have he : r/(1/k) = k*r := by field_simp
  unfold binaryD
  rw [he]
  rcases eq_or_lt_of_le hr1 with h | h
  · subst r
    simp
  have ha : 0 < 1-r := sub_pos.mpr h
  have hf := one_sub_inv_le_log_of_pos (div_pos ha hd)
  have hg := mul_le_mul_of_nonneg_left hf ha.le
  have halg : (1-r)*(1-((1-r)/(1-1/k))⁻¹) = 1/k-r := by
    field_simp [ha.ne', hk'.ne']
    ring
  rw [halg] at hg
  have hhi : log ((1-r)/(1-1/k)) ≤ 0 :=
    log_nonpos (div_nonneg ha.le hd.le) ((div_le_one hd).mpr (by linarith))
  constructor
  · linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hhi]

theorem thresholds {r k l : ℝ} (hk : 1 < k) (hr : 1/k ≤ r) (hr1 : r ≤ 1) :
    (2*l < binaryD r (1/k) → (1/r)*exp (2*l/r) < k) ∧
    ((1/r)*exp (1+2*l/r) < k → 2*l < binaryD r (1/k)) := by
  have ⟨lo,hi⟩ := rate_bounds hk hr hr1
  have hk' := lt_trans zero_lt_one hk
  have hr' := lt_of_lt_of_le (by positivity : 0 < 1/k) hr
  have hkr := mul_pos hk' hr'
  constructor
  · intro h
    have hlog : 2*l/r < log (k*r) := (div_lt_iff₀ hr').mpr (by linarith)
    have h' := (lt_log_iff_exp_lt hkr).mp hlog
    simpa [div_eq_inv_mul, mul_comm] using (div_lt_iff₀ hr').mpr h'
  · intro h
    have hx : exp (1+2*l/r) / r < k := by simpa [div_eq_inv_mul] using h
    have hy := (lt_log_iff_exp_lt hkr).mpr ((div_lt_iff₀ hr').mp hx)
    have hz := (div_lt_iff₀ hr').mp (show 2*l/r < log (k*r)-1 by linarith)
    linarith

private theorem log1134 :
    0.1257511 < log (1134/1000) ∧ log (1134/1000) < 0.125752 := by
  have h := abs_log_sub_add_sum_range_le (x := -(134/1000 : ℝ)) (by norm_num) 9
  norm_num [sum_range_succ] at h
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  constructor <;> linarith

theorem loss_interval : 0.111286 < loss 0.433 ∧ loss 0.433 < 0.111287 := by
  have h := log1134
  have h₁ := log_two_gt_d9
  have h₂ := log_two_lt_d9
  unfold loss
  rw [show (1-(0.433 : ℝ)) = (1134/1000)/2 by norm_num, log_div (by norm_num) (by norm_num)]
  constructor <;> linarith

theorem divergence_interval :
    0.2291810 < binaryD (1/32) (1/2^17) ∧ binaryD (1/32) (1/2^17) < 0.2291811 := by
  have h := abs_log_sub_add_sum_range_le (x := (4095/131071 : ℝ)) (by norm_num) 6
  norm_num [sum_range_succ] at h
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  have ha := log_two_gt_d9
  have hb := log_two_lt_d9
  unfold binaryD
  rw [show (1/32 : ℝ)/(1/2^17) = 2^12 by norm_num, log_pow,
      show (1-1/32 : ℝ)/(1-1/2^17) = 126976/131071 by norm_num]
  constructor <;> linarith

noncomputable def gapBound : ℝ :=
  (binaryD (1/32) (1/2^17) - 2 * loss 0.433) / 2^17

theorem gap_interval : 5.040 * 10^(-8 : ℤ) < gapBound ∧ gapBound < 5.043 * 10^(-8 : ℤ) := by
  have ⟨h₁, h₂⟩ := divergence_interval
  have ⟨h₃, h₄⟩ := loss_interval
  unfold gapBound
  constructor <;> norm_num <;> linarith

theorem gap_to_capacity {s₁ s₂ χ₁ χ₂ cap logN : ℝ}
    (hs : gapBound ≤ 2*s₁-s₂)
    (h₁ : χ₁ = logN - s₁) (h₂ : χ₂ = 2*logN - s₂) (hcap : χ₂/2 ≤ cap) :
    χ₁ + 2 / 10^8 < cap := by
  have h := gap_interval.1
  norm_num at h ⊢
  linarith

#print axioms loss_interval
#print axioms divergence_interval
#print axioms gap_interval
#print axioms gap_to_capacity
#print axioms thresholds
end QECNumbers
