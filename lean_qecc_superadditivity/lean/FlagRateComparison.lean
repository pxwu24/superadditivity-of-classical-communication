import FlagBases
import WordCapacity

namespace QECShor.FlagTensor
open Matrix Finset Filter QECShor.MatrixExtension QECShor.BlockEnsembles QECShor.WordKraus QECPauli
open scoped Topology Matrix ComplexOrder Kronecker
noncomputable section

theorem regularized_of_flagged_outputs {b t : ℕ} {K : Type} [Fintype K]
    (U : K → Matrix (Fin (2^b)) (Key b × Fin (2^t)) ℂ) (hc : ∑ k,(U k)ᴴ*U k=1)
    (F : Joint (Key b) (2^t) → State (2^b))
    (G : Joint ((Key b)×(Key b)) (2^(t+t)) → State (2^(b+b)))
    (first : firstState U hc = F ∘ densityEquiv (oneFlagBasis (Key b) (2^t)))
    (second : secondState U hc = pull (flat b) ∘ (G ∘ densityEquiv (twoFlagBasis (Key b) t)))
    (rate : chi S (@mixState (2^b)) F + 2/10^8 < chi S (@mixState (2^(b+b))) G/2) :
    ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi (wordChannel U hc) n / n) atTop (𝓝 R) ∧
      blockChi (wordChannel U hc) 1 + 2/10^8 < blockChi (wordChannel U hc) 2/2 ∧
      blockChi (wordChannel U hc) 2/2 ≤ R := by
  obtain ⟨r,hr,hl⟩ := memoryless_regularized_rate U hc
  have hfirst : chi entropy (@mixture _ _) (firstState U hc) = blockChi (wordChannel U hc) 1 := by
    change chi entropy (@mixture _ _) (pull (firstBasis _).symm ∘
      (wordChannel U hc 1 ∘ (densityEquiv (firstBasis _)).symm)) = _
    rw [pull_chi,chi_input_equiv]
    all_goals rfl
  have hsecond : chi entropy (@mixture _ _) (secondState U hc) = blockChi (wordChannel U hc) 2 := by
    change chi entropy (@mixture _ _) (pull (twoBasis _).symm ∘
      (wordChannel U hc 2 ∘ (densityEquiv (twoBasis _)).symm)) = _
    rw [pull_chi,chi_input_equiv]
    all_goals rfl
  rw [first,chi_input_equiv] at hfirst
  rw [second,pull_chi,chi_input_equiv] at hsecond
  refine ⟨r,hr,?_,hl⟩
  rw [← hfirst,← hsecond]
  exact rate

#print axioms regularized_of_flagged_outputs
end
end QECShor.FlagTensor
