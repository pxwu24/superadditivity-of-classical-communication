import QIT.Core.State
import BlockEnsembles

noncomputable section
namespace QECOperational
open QECShor QECShor.BlockEnsembles Finset
open scoped ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A]

def stateEquiv : Density A ≃ QIT.State A where
  toFun x := ⟨x.val,x.property.1,x.property.2⟩
  invFun x := ⟨x.matrix,x.pos,x.trace_eq_one⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Change of logarithm base for the spectral sum, including zero eigenvalues. -/
theorem spectral_bits_to_nats (x : QIT.State A) :
    (-(∑ i, if x.pos.isHermitian.eigenvalues i = 0 then 0 else
      x.pos.isHermitian.eigenvalues i * (Real.log (x.pos.isHermitian.eigenvalues i) / Real.log 2))) *
      Real.log 2 = entropy (stateEquiv.symm x) := by
  have hn : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  change _ = ∑ i, Real.negMulLog (x.pos.isHermitian.eigenvalues i)
  rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · simp [h,Real.negMulLog]
  · unfold Real.negMulLog
    field_simp

end QECOperational
