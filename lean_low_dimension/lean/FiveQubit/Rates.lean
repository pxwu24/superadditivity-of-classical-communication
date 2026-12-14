import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Passing from entropy estimates to communication rates

All decimals below are exact rationals in the reals. The logarithm bounds are
theorems in Mathlib. This file carries out the quantitative implication in
the Letter, separately from all channel-specific hypotheses.
-/

namespace FiveQubit.Rates

open Real

theorem log_bounds :
    0.6931471803 < log 2 ∧ log 2 < 0.6931471808 ∧
    1.6094379123 < log 5 ∧ log 5 < 1.6094379126 :=
  ⟨log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9⟩

theorem one_copy_threshold : log 5 / 2 < 0.804719 := by
  linarith only [log_five_lt_d9]

theorem entropy_margin : 0.001102 < 2 * (2.84849 - 2.04322) - log 5 := by
  linarith only [log_five_lt_d9]

theorem product_rate : (log 5 - 0.80527) / log 2 < 1.160170 := by
  have hpos : 0 < log 2 := by linarith only [log_two_gt_d9]
  apply (div_lt_iff₀ hpos).mpr
  linarith only [log_five_lt_d9, log_two_gt_d9]

theorem entangled_rate : 1.160964 < log 5 / log 2 / 2 := by
  have hpos : 0 < log 2 := by linarith only [log_two_gt_d9]
  apply (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
  apply (lt_div_iff₀ hpos).mpr
  linarith only [log_five_gt_d9, log_two_lt_d9]

theorem holevo_margin :
    0.001589 < log 5 / log 2 - 2 * ((log 5 - 0.80527) / log 2) := by
  have hpos : 0 < log 2 := by linarith only [log_two_gt_d9]
  rw [← mul_div_assoc, ← sub_div]
  apply (lt_div_iff₀ hpos).mpr
  linarith only [log_five_lt_d9, log_two_lt_d9]

/-- The one-sided bounds suffice. In particular, the two-use input need
not attain the exact two-use minimum output entropy. -/
theorem bounds {S₁ S₂ χ₁ χ₂ C : ℝ}
    (hS₁ : log 6 + 0.80527 ≤ S₁)
    (hS₂ : S₂ ≤ 2 * log 6 + log 5)
    (hχ₁ : χ₁ ≤ (log 5 - 0.80527) / log 2)
    (hχ₂ : log 5 / log 2 ≤ χ₂)
    (hC : χ₂ / 2 ≤ C) :
    0.001589 < χ₂ - 2 * χ₁ ∧ 0.001102 < 2 * S₁ - S₂ ∧
    0.000794 < C - χ₁ ∧ χ₁ < 1.160170 ∧ 1.160964 < C := by
  have hh : 0.001589 < χ₂ - 2 * χ₁ := by
    linarith only [holevo_margin, hχ₁, hχ₂]
  refine ⟨hh, ?_, ?_, hχ₁.trans_lt product_rate, ?_⟩
  · linarith only [entropy_margin, hS₁, hS₂]
  · linarith only [hh, hC]
  · linarith only [entangled_rate, hχ₂, hC]

/-- Specialization using the flag identities (14) and conditional entropy
estimates (21) and (27). The conclusion gives (2), (3), the capacity gap,
and the two comparisons in (28), in this order. -/
theorem conclusions {s₁ s₂ S₁ S₂ χ₁ χ₂ C : ℝ}
    (hs₁ : 0.80527 ≤ s₁) (hs₂ : s₂ ≤ log 5)
    (hS₁ : S₁ = log 6 + s₁) (hS₂ : S₂ = 2 * log 6 + s₂)
    (hχ₁ : χ₁ = (log 5 - s₁) / log 2)
    (hχ₂ : χ₂ = (2 * log 5 - s₂) / log 2)
    (hC : χ₂ / 2 ≤ C) :
    0.001589 < χ₂ - 2 * χ₁ ∧ 0.001102 < 2 * S₁ - S₂ ∧
    0.000794 < C - χ₁ ∧ χ₁ < 1.160170 ∧ 1.160964 < C := by
  have hn : 0 ≤ log 2 := by linarith only [log_two_gt_d9]
  apply bounds _ _ _ _ hC
  · linarith only [hS₁, hs₁]
  · linarith only [hS₂, hs₂]
  · rw [hχ₁]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hs₁ _) hn
  · rw [hχ₂]
    exact div_le_div_of_nonneg_right (by linarith only [hs₂]) hn

/-- A two-use code is one candidate in the regularized supremum. -/
theorem pair_le_capacity (χ : ℕ → ℝ)
    (hb : BddAbove (Set.range fun n : ℕ => χ (n + 1) / ((n : ℝ) + 1))) :
    χ 2 / 2 ≤ ⨆ n : ℕ, χ (n + 1) / ((n : ℝ) + 1) := by
  have h := le_ciSup hb 1
  norm_num at h
  exact h

end FiveQubit.Rates
