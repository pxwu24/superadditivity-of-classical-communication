import Numbers

/-! At the parameters of the Letter the entropy estimate in Eq. (6)
certifies a positive gap, whereas using Eq. (4) with the same certified
defect upper bound does not. This compares proof bounds only. -/
namespace QECNumbers
open Real

theorem sharp_bound_needed_at_certified_defect :
    2 * loss 0.433 < binaryD (1/32) (1/2^17) ∧
    binaryD (1/32) (1/2^17) < 2 * 2^17 * log (1 + (0.433 : ℝ)^2 / 2^17) := by
  constructor
  · linarith [loss_interval.2, divergence_interval.1]
  · have h := one_sub_inv_le_log_of_pos (show 0 < 1 + (0.433 : ℝ)^2 / 2^17 by norm_num)
    have hD := divergence_interval.2
    norm_num at h hD ⊢
    linarith

#print axioms sharp_bound_needed_at_certified_defect
end QECNumbers
