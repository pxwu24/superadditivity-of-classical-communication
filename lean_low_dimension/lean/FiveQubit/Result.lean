import FiveQubit.Physical
import FiveQubit.Blocks
import FiveQubit.Rates
import FiveQubit.Regularized

/-!
# Five input qubits, one remaining certificate obligation

`main_implication` has a single explicit hypothesis, Eq. (26).
`from_block_tests` makes available a more detailed sufficient input.
Neither declaration asserts that this input has been provided.

`achieved`, `min_two`, `chi_two`, `pair_rate` and `Simplex.entropy_moment`
are unconditional. No external numerical data is loaded into the kernel.
-/

namespace FiveQubit
open Real
noncomputable section

/-- Capacity here means the regularized Holevo expression. -/
def capacity : ℝ := regularized (chi phi) (chi phi₂)

/-- This part of the communication result is independent of the SDP. -/
theorem pair_rate : 1.160964 < capacity := by
  have h := pair_lower (chi phi) (chi phi₂)
  have hl : 1.160964 < log 5 / log 2 / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2), lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    linarith only [log_five_gt_d9, log_two_lt_d9]
  exact hl.trans_le ((div_le_div_of_nonneg_right chi_two (by norm_num)).trans h)

/-- The inequalities of Theorem 1, with entropy in nats and communication in bits. -/
def Result : Prop :=
  0.001589 < chi phi₂ - 2 * chi phi ∧
  0.001102 < 2 * minOutput phi - minOutput phi₂ ∧
  0.000794 < capacity - chi phi ∧
  chi phi < 1.160170 ∧ 1.160964 < capacity

theorem main_implication (eq26 : Tensor.DualInequality) : Result := by
  have cert := Tensor.certificate_of_dual eq26
  exact Rates.bounds (min_one cert) min_two (chi_one cert) chi_two
    (pair_lower (chi phi) (chi phi₂))

theorem from_block_tests {data : Blocks.Data} (passes : Blocks.Tests data) : Result :=
  main_implication (Blocks.dual_of_tests passes)

theorem strict_nonadditivity (eq26 : Tensor.DualInequality) :
    minOutput phi₂ < 2 * minOutput phi ∧
    2 * chi phi < chi phi₂ ∧ chi phi < capacity := by
  obtain ⟨hc,hs,hg,_,_⟩ := main_implication eq26
  exact ⟨by linarith only [hs], by linarith only [hc], by linarith only [hg]⟩

/-- A converse diagnostic. If an input breaks the one-copy bound, no
matrix satisfying Eq. (26) exists, regardless of any numerical transcript. -/
theorem refute_certificate (ρ : State (Fin 32)) (bad : avgS (one ρ) < 0.80527) :
    ¬Tensor.DualInequality := fun d => not_lt.mpr (Tensor.uniform_entropy d ρ) bad

end
end FiveQubit

#print axioms FiveQubit.pair_rate
#print axioms FiveQubit.main_implication
#print axioms FiveQubit.from_block_tests
#print axioms FiveQubit.strict_nonadditivity
