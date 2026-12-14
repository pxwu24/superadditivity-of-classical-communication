import FiveQubit.Witness
import FiveQubit.FullPair

/-!
# The actual 32 → 30 channel and its tensor square

The implementation of the second channel places the two flags next to
each other. The identity below is on all density matrices, including those
entangled across uses. It explicitly exhibits the independent Kraus operators.
-/
namespace FiveQubit
open Matrix Finset Real Gates
open scoped Kronecker
noncomputable section

def phi₂ (ρ : State Ten) := paired (reset₂ ρ)

def inputs (w : Site) : State Ten := encode₂ (word w)

theorem physical_one (ρ : State Five) :
    (phi ρ).mat = ∑ p, combinedK p * ρ.mat * (combinedK p)ᴴ :=
  (channel_eq ρ).trans (combinedK_channel _)

theorem physical_two (ρ : State Ten) :
    (phi₂ ρ).mat =
      (∑ p : KrausIndex, ∑ q : KrausIndex,
       (combinedK p ⊗ₖ combinedK q) * ρ.mat * (combinedK p ⊗ₖ combinedK q)ᴴ).submatrix
        packOutput packOutput :=
  full_pair_channel_eq ρ

theorem physical_word (w : Site) : phi₂ (inputs w) = paired (word w) := by
  rw [phi₂, inputs, reset₂_encode₂]

theorem joint_output_entropy (w : Site) :
    (phi₂ (inputs w)).entropy = 2 * log 6 + log 5 := by
  rw [physical_word, word_entropy]

theorem joint_avg_eq :
    average phi₂ (Ensemble.uniform inputs) = average paired (Ensemble.uniform word) := by
  apply State.ext
  change ∑ w : Site, (Fintype.card Site : ℝ)⁻¹ • (phi₂ (inputs w)).mat =
    ∑ w : Site, (Fintype.card Site : ℝ)⁻¹ • (paired (word w)).mat
  simp only [physical_word]

/-- A fully explicit ensemble for two uses of the five-qubit channel. -/
theorem achieved : info phi₂ (Ensemble.uniform inputs) = log 5 / log 2 := by
  rw [info_uniform _ _ joint_output_entropy, joint_avg_eq, average_entropy]
  ring

theorem min_two : minOutput phi₂ ≤ 2 * log 6 + log 5 :=
  (minOutput_le phi₂ (inputs (0,0))).trans_eq (joint_output_entropy (0,0))

theorem chi_two : log 5 / log 2 ≤ chi phi₂ :=
  achieved.ge.trans (info_le_chi _ _)

end
end FiveQubit

#print axioms FiveQubit.achieved
#print axioms FiveQubit.min_two
#print axioms FiveQubit.chi_two
