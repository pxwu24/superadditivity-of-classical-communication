import WordCapacity
import DressedWords
import FlagTensorOutput

namespace QECShor.FlagTensor
open Matrix Finset QECShor.MatrixExtension QECShor.BlockEnsembles QECShor.WordKraus QECPauli
open scoped Matrix ComplexOrder Kronecker
noncomputable section
variable {t b : ℕ} {K : Type} [Fintype K]
  (V : K → Matrix (Fin (2^b)) (Fin (2^t)) ℂ) (hc : ∑ k,(V k)ᴴ*V k=1)
local notation "FAM" => flagFamily (W b) V

theorem first_flagged_output
    (F : Mat (2^t) →ₗ[ℂ] Mat (2^b)) (hF : ∀ a : State (2^t), (F a.val).PosSemidef ∧ (F a.val).trace=1)
    (hFV : ∀ X, ∑ k,V k*X*(V k)ᴴ = F X) (fallback : State (2^t)) (x : Density (Key b × Fin (2^t))) :
    firstState FAM (dress_complete _ _ hc) x =
      physical F (W b) hF fallback (pull (oneFlagBasis (Key b) (2^t)).symm x) := by
  apply Subtype.ext
  rw [firstState_formula,dress_formula]
  simp_rw [hFV]
  rfl

theorem second_flagged_output
    (G : Mat (2^(t+t)) →ₗ[ℂ] Mat (2^(b+b))) (hG : ∀ a : State (2^(t+t)), (G a.val).PosSemidef ∧ (G a.val).trace=1)
    (hGV : ∀ X : Sq (Fin (2^t)×Fin (2^t)), ∑ s,∑ k, (V s ⊗ₖ V k)*X*(V s ⊗ₖ V k)ᴴ =
        (G (X.submatrix (flat t).symm (flat t).symm)).submatrix (flat b) (flat b))
    (fallback : State (2^(t+t))) (x : Density ((Key b × Fin (2^t)) × (Key b × Fin (2^t)))) :
    secondState FAM (dress_complete _ _ hc) x =
      pull (flat b) (physical G (pairedRotation b b) hG fallback (pull (twoFlagBasis (Key b) t).symm x)) := by
  apply Subtype.ext
  rw [secondState_formula]
  exact flagged_square_matrix V G hG hGV fallback x

#print axioms first_flagged_output
#print axioms second_flagged_output
end
end QECShor.FlagTensor
