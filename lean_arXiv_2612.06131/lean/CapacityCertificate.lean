import PairHolevo
import Regularization

/-! One- and two-letter Holevo quantities of the Pauli extensions with
the same output alphabet on each use. The entropy deficit directly yields
an achievable two-letter Holevo rate. -/
namespace QECShor.FlagTensor
open QECShor.MatrixExtension QECPauli QECNumbers
open scoped ComplexOrder
noncomputable section

theorem two_letter_advantage (b : ℕ) {d₁ d₂ : ℕ}
    (a₁ : State d₁) (a₂ : State d₂)
    (F : Mat d₁ →ₗ[ℂ] Mat (2^b)) (G : Mat d₂ →ₗ[ℂ] Mat (2^(b+b)))
    (hF : ∀ a : State d₁, (F a.val).PosSemidef ∧ (F a.val).trace = 1)
    (hG : ∀ a : State d₂, (G a.val).PosSemidef ∧ (G a.val).trace = 1)
    (gap : gapBound ≤ 2 * sInf (Set.range (S ∘ stateMap F hF)) -
      sInf (Set.range (S ∘ stateMap G hG))) :
    chi S (@mixState (2^b)) (physical F (W b) hF a₁) + 2/10^8 <
      chi S (@mixState (2^(b+b))) (physical G (pairedRotation b b) hG a₂) / 2 := by
  rw [pauli_extension_chi, paired_extension_chi]
  have h := gap_interval.1
  norm_num at h
  linarith

#print axioms two_letter_advantage
end
end QECShor.FlagTensor
