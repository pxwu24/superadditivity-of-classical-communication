import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Rounding the number of messages to an integer changes the finite-N
rate. The difference from the limiting rate is at most 1/(2N) bits. -/

noncomputable section
namespace FiveQubit.FinalGate.Coding
open Filter Real
open scoped Topology

def messages (ε : ℝ) (n : ℕ) : ℕ := ⌊(5:ℝ)^((1-ε)*(n:ℝ))⌋₊
def rate (ε : ℝ) (n : ℕ) := log (messages ε n) / (2 * n * log 2)
def target (ε : ℝ) := (1-ε)*log 5 / (2*log 2)

theorem messages_pos {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) : 0 < messages ε n :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by norm_num) (mul_nonneg (sub_nonneg.mpr hε)
    (Nat.cast_nonneg _)))

theorem rounded_rate {ε : ℝ} (hε : ε ≤ 1) {n : ℕ} (hn : 0 < n) :
    target ε - (1/2:ℝ)/n ≤ rate ε n ∧ rate ε n ≤ target ε := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : (1:ℝ) ≤ messages ε n := by exact_mod_cast messages_pos hε n
  let x : ℝ := (5:ℝ)^((1-ε)*(n:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hr : x < (messages ε n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hb : (messages ε n : ℝ) ≤ x := Nat.floor_le hx.le
  have hl : log (x/2) ≤ log (messages ε n) :=
    log_le_log (by positivity) (by linarith)
  have hu : log (messages ε n) ≤ log x := log_le_log (by linarith) hb
  have he : log x = ((1-ε)*(n:ℝ))*log 5 := log_rpow (by norm_num) _
  rw [log_div hx.ne' (by norm_num),he] at hl
  rw [he] at hu
  unfold rate target
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right hl (by positivity))
    apply le_of_eq
    field_simp
  · refine le_trans (div_le_div_of_nonneg_right hu (by positivity)) ?_
    apply le_of_eq
    field_simp

theorem rate_limit {ε : ℝ} (hε : ε ≤ 1) : Tendsto (rate ε) atTop (nhds (target ε)) := by
  have lo : Tendsto (fun n : ℕ => target ε - (1/2:ℝ)/n) atTop (nhds (target ε)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := target ε)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    ((eventually_gt_atTop 0).mono (fun _ hn => (rounded_rate hε hn).1))
    ((eventually_gt_atTop 0).mono (fun _ hn => (rounded_rate hε hn).2))

theorem error_limit {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((messages ε n - 1 : ℕ) : ℝ) * (5^n : ℝ)⁻¹)
      atTop (nhds 0) := by
  have ha : (5:ℝ)^(1-ε) < 5 := by
    simpa only [rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (show (1:ℝ)<5 by norm_num) (show 1-ε < 1 by linarith)
  have h : (5:ℝ)^(1-ε)/5 < 1 := (div_lt_one (by norm_num : (0:ℝ)<5)).mpr ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h) ?_ ?_
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · intro n
    dsimp only
    rw [div_pow,div_eq_mul_inv,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤5)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le (messages ε n) 1))
      (Nat.floor_le (by positivity))

end FiveQubit.FinalGate.Coding
