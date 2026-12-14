import FiveQubit.Joint
import FiveQubit.Flagged
import FiveQubit.Communication
import FiveQubit.One

/-!
# Exact two-copy information and one-copy upper bound

Here the minimum is an infimum over density matrices and the Holevo
quantity is a supremum over arbitrary finite ensembles. No equality
with a specific one-copy optimizer is assumed. The two-copy calculation
does not use the one-copy certificate.
-/
namespace FiveQubit
open Finset Real Matrix Gates
noncomputable section

def phi (ρ : State (Fin 32)) : State Output := State.flagged (one ρ)
def paired (ρ : State (Site × Site)) : State ((Gates.Flag × Gates.Flag) × Site) :=
  State.flagged (pair ρ)

theorem single_output_bound (cert : Certificate) (ρ : State (Fin 32)) :
    log 6 + 0.80527 ≤ (phi ρ).entropy := by
  rw [phi, State.entropy_flagged]
  have hc : (Fintype.card Gates.Flag : ℝ) = 6 := by norm_num [Fintype.card_prod,Gates.Flag,ZMod.card]
  have h := one_bound cert ρ
  rw [avgS, mean, hc] at h
  rw [hc]
  exact add_le_add_right h _

theorem min_one (cert : Certificate) :
    log 6 + 0.80527 ≤ minOutput phi :=
  le_minOutput _ (State.mixed _) (single_output_bound cert)

theorem chi_one (cert : Certificate) :
    chi phi ≤ (log 5 - 0.80527) / log 2 := by
  have h := chi_le phi (State.mixed _) (single_output_bound cert)
  have hc : (Fintype.card Output : ℝ) = 6 * 5 := by
    norm_num [Fintype.card_prod,Output,Gates.Flag,F,ZMod.card]
  rw [hc, log_mul (by norm_num) (by norm_num)] at h
  convert h using 1
  ring

theorem word_entropy (w : Site) : (paired (word w)).entropy = 2 * log 6 + log 5 := by
  rw [paired, State.entropy_flagged]
  have c : (Fintype.card (Gates.Flag × Gates.Flag) : ℝ) = 6 * 6 := by
    norm_num [Fintype.card_prod,Gates.Flag,ZMod.card]
  have h : ∀ t : Gates.Flag × Gates.Flag, (pair (word w) t).entropy = log 5 :=
    fun t => FiveQubit.Joint.pair_entropy t.1 t.2 w
  simp only [h, sum_const, card_univ, nsmul_eq_mul, c, log_mul (by norm_num : (6:ℝ) ≠ 0)
    (by norm_num : (6:ℝ) ≠ 0)]
  ring

theorem average_word : average paired (Ensemble.uniform word) =
    State.flagged (fun _ : Gates.Flag × Gates.Flag => State.mixed Site) := by
  let E := Ensemble.uniform word
  change State.blend E.p E.nonneg E.normalized
    (fun w => State.flagged (pair (word w))) = _
  rw [State.blend_flagged E.p E.nonneg E.normalized (fun w => pair (word w))]
  apply congrArg State.flagged
  funext t
  apply State.ext
  change ∑ w : Site, (Fintype.card Site : ℝ)⁻¹ • (pair (word w) t).mat =
    (Fintype.card Site : ℝ)⁻¹ • (1 : Matrix Site Site ℂ)
  rw [← Finset.smul_sum, FiveQubit.Joint.pair_sum t.1 t.2]

theorem average_entropy :
    (average paired (Ensemble.uniform word)).entropy = 2 * log 6 + 2 * log 5 := by
  rw [average_word, State.entropy_flagged]
  have c : (Fintype.card (Gates.Flag × Gates.Flag) : ℝ) = 6 * 6 := by norm_num [Fintype.card_prod,Gates.Flag,ZMod.card]
  have d : (Fintype.card Site : ℝ) = 5 * 5 := by norm_num [Fintype.card_prod,Site,F,ZMod.card]
  rw [State.mixed_entropy, sum_const, card_univ, nsmul_eq_mul, c, d,
    log_mul (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (6:ℝ) ≠ 0),
    log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  ring

/-- The particular ensemble gives log₂ 5 bits before any optimization. -/
theorem pair_information : info paired (Ensemble.uniform word) = log 5 / log 2 := by
  rw [info_uniform _ _ word_entropy, average_entropy]
  ring

end
end FiveQubit
#print axioms FiveQubit.pair_information
#print axioms FiveQubit.chi_one
