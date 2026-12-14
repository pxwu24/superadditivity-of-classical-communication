import FiveQubit.FinalRates
import FiveQubit.FinalFold
import FiveQubit.FinalGate
import FiveQubit.FinalLiftClass

/-!
# Five qubits, 25 active levels, seven relabelled levels

The flags are ordered by the permutation FinalGate.idx. FinalGate.power
identifies these gates with the powers of J. Fold.phi uses the two Kraus
branches K and K R in the submitted manuscript. Entropies are in nats.
The definitions of chi and Fold.capacity use bits. Capacity denotes
the regularized Holevo expression. The coding theorem is external.
-/
namespace FiveQubit.Letter
open Real FinalCertificate
noncomputable section

theorem identities :
    minOutput Fold.phi = log 6 + s₁ ∧
    minOutput Fold.phi₂ = 2 * log 6 + s₂ ∧
    chi Fold.phi = (log 5 - s₁) / log 2 ∧
    chi Fold.phi₂ = (2 * log 5 - s₂) / log 2 := by
  rw [Fold.min_one_eq,Fold.min_two_eq,Fold.chi_one_eq,Fold.chi_two_eq]
  exact ⟨min_eq_one,min_eq_two,chi_eq_one,chi_eq_two⟩

theorem same_gap :
    2 * minOutput Fold.phi - minOutput Fold.phi₂ =
      (chi Fold.phi₂ - 2 * chi Fold.phi) * log 2 := by
  rw [Fold.min_one_eq,Fold.min_two_eq,Fold.chi_one_eq,Fold.chi_two_eq,gap_identity,
    div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]

/-- Entirely independent of the numerical certificate. -/
theorem pair :
    s₂ ≤ log 5 ∧ 1.160964 < log 5 / log 2 / 2 ∧
    log 5 / log 2 / 2 ≤ Fold.capacity := by
  rw [Fold.capacity_eq]
  exact ⟨s₂_upper, Rates.entangled_rate,
    (div_le_div_of_nonneg_right chi_two (by norm_num)).trans (pair_lower _ _)⟩

def Statement : Prop :=
  0.805289 ≤ s₁ ∧ s₂ ≤ log 5 ∧
  2 * minOutput Fold.phi - minOutput Fold.phi₂ =
    (chi Fold.phi₂ - 2 * chi Fold.phi) * log 2 ∧
  0.001140 < 2 * minOutput Fold.phi - minOutput Fold.phi₂ ∧
  0.001644 < chi Fold.phi₂ - 2 * chi Fold.phi ∧
  chi Fold.phi < 1.160142 ∧
  1.160142 < log 5 / log 2 / 2 ∧
  log 5 / log 2 / 2 ≤ Fold.capacity ∧
  0.000822 < Fold.capacity - chi Fold.phi

/-- The only premise is the upper bound on the specified real SDP. -/
theorem main (h : SDPBound) : Statement := by
  obtain ⟨hs,hc,hr,hχ⟩ := stronger h
  obtain ⟨h₂,h₅,hcap⟩ := pair
  refine ⟨single_bound h,h₂,same_gap,?_,?_,?_,?_,hcap,?_⟩
  · rwa [Fold.min_one_eq,Fold.min_two_eq]
  · rwa [Fold.chi_one_eq,Fold.chi_two_eq]
  · rwa [Fold.chi_one_eq]
  · exact lt_trans (by norm_num) h₅
  · rwa [Fold.capacity_eq,Fold.chi_one_eq]

theorem from_witness (h : Final.DualInequality) : Statement := main (from_dual h)

theorem from_blocks {d : Data} (h : Checks d) : Statement := from_witness (certify h)

theorem strict (h : SDPBound) :
    minOutput Fold.phi₂ < 2 * minOutput Fold.phi ∧
    2 * chi Fold.phi < chi Fold.phi₂ ∧ chi Fold.phi < Fold.capacity := by
  obtain ⟨_,_,_,a,b,_,_,_,c⟩ := main h
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

end
end FiveQubit.Letter

#print axioms FiveQubit.Letter.pair
#print axioms FiveQubit.Letter.main
#print axioms FiveQubit.Letter.from_blocks
#print axioms FiveQubit.Letter.strict
