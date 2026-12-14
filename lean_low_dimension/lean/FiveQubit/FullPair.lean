import FiveQubit.ChannelEq
import FiveQubit.TwoReset

/-!
# Two independent uses on an arbitrary ten-qubit state

The same Kraus list represents the one-use channel and, by all ordered
tensor products, the two-use channel. This also identifies the precise
permutation needed to move both flags to the front.
-/
open Matrix Finset
open scoped Kronecker
noncomputable section

namespace FiveQubit.Gates

abbrev KrausIndex := Env × ResetIndex

def combinedK (p : KrausIndex) : Matrix Output Five ℂ := K p.1 * resetK p.2

theorem combinedK_complete : ∑ p, (combinedK p)ᴴ * combinedK p = 1 := by
  have h (z : Env) (i : ResetIndex) :
      (combinedK (z,i))ᴴ * combinedK (z,i) =
      (resetK i)ᴴ * ((K z)ᴴ * K z) * resetK i := by
    simp only [combinedK, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, kraus_complete, Matrix.mul_one,
    resetK_complete]

theorem combinedK_channel (ρ : Matrix Five Five ℂ) :
    channel ρ = ∑ p, combinedK p * ρ * (combinedK p)ᴴ := by
  rw [channel, activeChannel, ← resetK_apply, Fintype.sum_prod_type
    (fun p : KrausIndex => combinedK p * ρ * (combinedK p)ᴴ)]
  simp only [Matrix.mul_sum, Matrix.sum_mul, combinedK, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Kraus tensor square on the full ten-qubit input. -/
def channelTensor (ρ : Matrix Ten Ten ℂ) : Matrix (Output × Output) (Output × Output) ℂ :=
  ∑ p : KrausIndex, ∑ q : KrausIndex,
    (combinedK p ⊗ₖ combinedK q) * ρ * (combinedK p ⊗ₖ combinedK q)ᴴ

theorem channelTensor_eq (ρ : State Ten) :
    pairChannel (reset₂ ρ).mat = channelTensor ρ.mat := by
  have h (z w : Env) (i j : ResetIndex) :
      (K z ⊗ₖ K w) * (resetK₂ (i,j) * ρ.mat * (resetK₂ (i,j))ᴴ) * (K z ⊗ₖ K w)ᴴ =
      (combinedK (z,i) ⊗ₖ combinedK (w,j)) * ρ.mat *
        (combinedK (z,i) ⊗ₖ combinedK (w,j))ᴴ := by
    simp only [combinedK, resetK₂, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have p (f : KrausIndex → Matrix (Output × Output) (Output × Output) ℂ) :
      (∑ x, f x) = ∑ z : Env, ∑ i : ResetIndex, f (z,i) := Fintype.sum_prod_type f
  have p₂ (f : ResetIndex × ResetIndex → Matrix Joint Joint ℂ) :
      (∑ x, f x) = ∑ i, ∑ j, f (i,j) := Fintype.sum_prod_type f
  simp only [pairChannel, channelTensor, reset₂, p, p₂, Matrix.mul_sum, Matrix.sum_mul, h]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem channelTensor_product (A B : Matrix Five Five ℂ) :
    channelTensor (A ⊗ₖ B) = channel A ⊗ₖ channel B := by
  rw [combinedK_channel, combinedK_channel]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [channelTensor, Matrix.sum_apply, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem full_pair_channel_eq (ρ : State Ten) :
    (State.flagged (pair (reset₂ ρ))).mat =
      (channelTensor ρ.mat).submatrix packOutput packOutput := by
  rw [pair_channel_eq, channelTensor_eq]

theorem active_pair_subchannel (ρ : State Joint) :
    (State.flagged (pair ρ)).mat =
      (channelTensor (encode₂ ρ).mat).submatrix packOutput packOutput := by
  rw [← full_pair_channel_eq, reset₂_encode₂]

end FiveQubit.Gates
