import OperationalChannelCapacity
import OperationalDirect
import PhysicalCapacity

noncomputable section
namespace QECOperational
open Matrix QECShor.BlockEnsembles QECShor.WordKraus QECShor.FlagTensor
open scoped Matrix
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]
  [Nonempty I] [Nonempty O] (V : K → Matrix O I ℂ) (h : ∑ k,(V k)ᴴ*V k=1)

/-- The operational coding capacity converted from QuAIR's bits to the
natural-logarithm units of the manuscript. -/
def capacityNats : ℝ := Real.log 2 * QIT.Channel.classicalCapacity.{0,0,0} (ofKraus V h)

theorem two_use_achievable :
    QIT.Channel.IsAchievableClassicalRate.{0,0,0} (ofKraus V h)
      ((blockChi (wordChannel V h) 2 / 2) / Real.log 2) := by
  have attainable := achievable_block_rate (ofKraus V h) 2 (by decide)
  rw [block_holevo_bits] at attainable
  convert attainable using 1
  push_cast
  ring

theorem two_use_le_operational :
    blockChi (wordChannel V h) 2 / 2 ≤ capacityNats V h := by
  have bound := block_rate_le_coding_capacity (ofKraus V h) 2 (by decide)
  rw [block_holevo_bits] at bound
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = Real.log 2 * ((blockChi (wordChannel V h) 2 / Real.log 2) / (2 : ℝ)) := by
      field_simp [ne_of_gt pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound pos.le

def CodingAdvantage : Prop :=
  blockChi (wordChannel V h) 1 + 2/10^8 < blockChi (wordChannel V h) 2 / 2 ∧
    blockChi (wordChannel V h) 2 / 2 ≤ capacityNats V h ∧
    QIT.Channel.IsAchievableClassicalRate.{0,0,0} (ofKraus V h)
      ((blockChi (wordChannel V h) 2 / 2) / Real.log 2)

theorem coding_advantage_of_pair (hc : RateAdvantage V h) : CodingAdvantage V h := by
  obtain ⟨_,_,pair,_⟩ := hc
  exact ⟨pair,two_use_le_operational V h,two_use_achievable V h⟩
end QECOperational

namespace QECPaper
open Matrix QECVerification QECReal QECPauli QECShor.FlagTensor QECC.Construction QECOperational
open scoped Matrix

@[irreducible] def paperCodingRates {n d : ℕ} [NeZero d] (hn : n=2^50)
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) : Prop := by
  subst n
  exact CodingAdvantage (flagFamily (W 50) (dataFamily U J)) (dress_complete _ _ (data_complete U J hJ)) ∧
    CodingAdvantage (flagFamily (W 17) (labelFamily U J)) (dress_complete _ _ (labelFamily_complete U J hJ))

theorem paper_coding_rates {n d : ℕ} [NeZero d] (hn : n=2^50)
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1)
    (hr : paperRates hn U J hJ) : paperCodingRates hn U J hJ := by
  subst n
  unfold paperRates at hr
  unfold paperCodingRates
  exact ⟨coding_advantage_of_pair _ _ hr.1,coding_advantage_of_pair _ _ hr.2⟩

def actualCodingRates (q : ArrayQ) : Prop :=
  paperCodingRates physical_register_size (circuitUnitary q physicalFlip physicalFlip_isometry)
    (circuitEncoder physicalFlip) (circuitEncoder_isometry physicalFlip physicalFlip_isometry)

/-- Both Pauli-extended channels of the selected array satisfy the capacity
separation for operational maximal-error decoding. -/
theorem december3_operational_coding : actualCodingRates chosenArray :=
  paper_coding_rates _ _ _ _ december3_regularized_rates

#print axioms december3_operational_coding
end QECPaper
