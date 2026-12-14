import FiveQubit.FinalFoldBranches
import FiveQubit.FinalFoldCovariance
import FiveQubit.FinalGeneralOrbit

/-! The rate identity for every number of uses. Entropy is in nats,
and the Holevo information in this repository is in bits. -/
noncomputable section
namespace FiveQubit.Fold
open Gates

theorem chi_active_n (n : ℕ) :
    chi (uses n K kraus_complete) =
    (n * Real.log (Fintype.card Output) - minOutput (uses n K kraus_complete)) /
      Real.log 2 :=
  General.chi_uses K kraus_complete Twirl.R Y Twirl.R_unitary Y_unitary covariance twirl n

theorem chi_eq_n (n : ℕ) :
    chi (tensorChannel n) = (n * Real.log 5 - sN n) / Real.log 2 := by
  have hc : (Fintype.card Output : ℝ) = 6 * 5 :=
    by norm_num [Output,Fintype.card_prod,Gates.Flag,F,ZMod.card]
  rw [tensor_eq,chi_surj _ _ (fold_n_onto n),chi_active_n,min_active_n,
    hc,Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem chi_nats (n : ℕ) :
    chi (tensorChannel n) * Real.log 2 = n * Real.log 5 - sN n := by
  rw [chi_eq_n,div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]

end FiveQubit.Fold
