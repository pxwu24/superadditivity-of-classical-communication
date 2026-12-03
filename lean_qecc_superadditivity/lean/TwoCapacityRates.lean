import FlagCapacity
import PhysicalProducts

/-! Both Pauli-extended physical variants: the limiting regularized
Holevo rate exceeds the optimized one-use Holevo information of the same
map by the printed amount. -/
namespace QECShor.FlagTensor
open Matrix Finset Filter QECPaper QECVerification QECC.Tensor QECC.LabelOutput QECPauli
open QECShor.MatrixExtension QECShor.BlockEnsembles QECShor.WordKraus
open scoped Topology Matrix ComplexOrder
noncomputable section
variable {d b : ℕ} [NeZero d] (U : Fin (2^17) → unitary (Physical (2^b)))
  (J : Matrix (Fin (2^b)) (Fin d) ℂ) (hJ : Jᴴ*J=1)
  (ru : ∀ i,(asMatrix U i).map star=asMatrix U i) (rp : (J*Jᴴ).map star=J*Jᴴ)
  (hn : 2^b=2^50) (hd : d=2^45) (defect : codeDefect U J ≤ 0.433)

def RateAdvantage {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]
    (V : K → Matrix O I ℂ) (h : ∑ k,(V k)ᴴ*V k=1) : Prop :=
  ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi (wordChannel V h) n/n) atTop (𝓝 R) ∧
    blockChi (wordChannel V h) 1 + 2/10^8 < blockChi (wordChannel V h) 2/2 ∧
    blockChi (wordChannel V h) 2/2 ≤ R

private def seed (v : ℕ) [NeZero v] : State v := ⟨uniformMat v,uniform_density⟩

include ru rp hn hd defect

theorem data_regularized_from_defect : RateAdvantage (flagFamily (W b) (dataFamily U J))
    (dress_complete _ _ (data_complete U J hJ)) := by
  let F := krausMap (asMatrix U) (J*Jᴴ)
  let G := baseSquare (asMatrix U) (J*Jᴴ)
  exact regularized_flagged_advantage (t:=b) (b:=b) (dataFamily U J) (data_complete U J hJ) F G
    (singleBaseState U J hJ) (pairBaseState U J hJ ru rp)
    (data_action U J) (data_pair_action U J) (seed _) (seed _)
    (physical_rate_of_defect U J hJ ru rp hn hd defect _ _)

theorem label_regularized_from_defect : RateAdvantage (flagFamily (W 17) (labelFamily U J))
    (dress_complete _ _ (labelFamily_complete U J hJ)) := by
  let F := labelLinear (asMatrix U) (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1
  let G := flattenedPair (asMatrix U) (J*Jᴴ)
  exact regularized_flagged_advantage (t:=b) (b:=17) (labelFamily U J) (labelFamily_complete U J hJ) F G
    (single_label_out U J hJ) (pair_label_out U J hJ)
    (label_action U J hJ) (label_pair_action U J ru rp) (seed _) (seed _)
    (label_two_letter_rate U J hJ hn hd defect _ _)

#print axioms data_regularized_from_defect
#print axioms label_regularized_from_defect
end
end QECShor.FlagTensor
