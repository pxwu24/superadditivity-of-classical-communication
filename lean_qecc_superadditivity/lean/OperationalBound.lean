import OperationalMeasurement
import QIT.Coding.Classical.HSW

/-! An elementary upper bound makes the supremum of operationally
achievable rates well defined. A decoder with error at most one half
has at most twice the output dimension many messages. -/
namespace QECC.Operational
open QIT Finset Matrix
open scoped ComplexOrder MatrixOrder NNReal
universe u v w
noncomputable section
variable {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b]

private theorem tensor_card (b : Type v) [Fintype b] (n : ℕ) :
    Fintype.card (QIT.TensorPower b n) = Fintype.card b ^ n := by
  induction n with
  | zero => exact (Fintype.card_punit).trans (pow_zero _).symm
  | succ n ih =>
    change Fintype.card (b × QIT.TensorPower b n) = _
    rw [Fintype.card_prod,ih,pow_succ']

theorem achievable_bdd (N : QIT.Channel a b) :
    BddAbove {R : ℝ | QIT.Channel.IsAchievableClassicalRate.{u,v,w} N R} := by
  refine ⟨QIT.log2 (Fintype.card b:ℝ)+2,?_⟩
  intro R hR
  obtain ⟨n₀,alln⟩ := hR (1:ℝ) (by norm_num) (1/2:ℝ) (by norm_num)
  let n := n₀+1
  have hn : 0<n := Nat.succ_pos _
  obtain ⟨M,hf,hd,hnM,C,rate,err⟩ := alln n (Nat.le_succ _)
  letI : Fintype M := hf
  letI : DecidableEq M := hd
  letI : Nonempty M := hnM
  have hc := message_count C.outputState C.decoder err
  rw [tensor_card,Nat.cast_pow] at hc
  have h := bounded_message_rate (m:=Fintype.card M) (d:=Fintype.card b) Fintype.card_pos Fintype.card_pos hn hc
  change R-1 ≤ QIT.hswMessageRate M n at rate
  rw [QIT.hswMessageRate,if_neg hn.ne'] at rate
  unfold QIT.log2 at rate ⊢
  linarith

#print axioms achievable_bdd
end
end QECC.Operational
