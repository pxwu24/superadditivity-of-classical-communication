import FlagEndpoints
import FlagRateComparison

/-! Operationally relevant lower bound for regularized Holevo information
of the channel with two independent classical Pauli controls. -/
namespace QECShor.FlagTensor
open Matrix Finset Filter QECShor.MatrixExtension QECShor.BlockEnsembles QECShor.WordKraus QECPauli
open scoped Topology Matrix ComplexOrder Kronecker
noncomputable section
variable {t b : ℕ} {K : Type} [Fintype K]
  (V : K → Matrix (Fin (2^b)) (Fin (2^t)) ℂ) (hc : ∑ k,(V k)ᴴ*V k=1)
local notation "FAM" => flagFamily (W b) V

theorem regularized_flagged_advantage
    (F : Mat (2^t) →ₗ[ℂ] Mat (2^b)) (G : Mat (2^(t+t)) →ₗ[ℂ] Mat (2^(b+b)))
    (hF : ∀ a : State (2^t), (F a.val).PosSemidef ∧ (F a.val).trace=1)
    (hG : ∀ a : State (2^(t+t)), (G a.val).PosSemidef ∧ (G a.val).trace=1)
    (hFV : ∀ X, ∑ k,V k*X*(V k)ᴴ = F X)
    (hGV : ∀ X : Sq (Fin (2^t)×Fin (2^t)), ∑ s,∑ k, (V s ⊗ₖ V k)*X*(V s ⊗ₖ V k)ᴴ =
        (G (X.submatrix (flat t).symm (flat t).symm)).submatrix (flat b) (flat b))
    (a : State (2^t)) (a₂ : State (2^(t+t)))
    (rate : chi S (@mixState (2^b)) (physical F (W b) hF a) + 2/10^8 <
      chi S (@mixState (2^(b+b))) (physical G (pairedRotation b b) hG a₂)/2) :
    ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi (wordChannel FAM (dress_complete _ _ hc)) n / n) atTop (𝓝 R) ∧
      blockChi (wordChannel FAM (dress_complete _ _ hc)) 1 + 2/10^8 <
        blockChi (wordChannel FAM (dress_complete _ _ hc)) 2 / 2 ∧
      blockChi (wordChannel FAM (dress_complete _ _ hc)) 2 / 2 ≤ R := by
  apply regularized_of_flagged_outputs FAM (dress_complete _ _ hc) _ _ _ _ rate
  · exact funext (first_flagged_output V hc F hF hFV a)
  · exact funext (second_flagged_output V hc G hG hGV a₂)

#print axioms regularized_flagged_advantage
end
end QECShor.FlagTensor
