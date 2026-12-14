import FiveQubit.Gates
import FiveQubit.State
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Two independent uses, with both classical flags fixed. -/
noncomputable section
namespace FiveQubit.Gates
open Matrix Finset ZMod AddChar
open scoped Kronecker ComplexOrder

abbrev Joint := Site × Site

def reorder : Joint ≃ Joint where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def U₂ (ij : Flag × Flag) := U ij.1 ⊗ₖ U ij.2

theorem U₂_isometry (ij : Flag × Flag) : (U₂ ij)ᴴ * U₂ ij = 1 := by
  unfold U₂
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, U_isometry, U_isometry,
    one_kronecker_one]

def branch (ij : Flag × Flag) (A : Matrix Joint Joint ℂ) : Matrix Site Site ℂ :=
  ∑ e : Site, (U₂ ij * A * (U₂ ij)ᴴ).submatrix
    (fun y => reorder (y,e)) (fun y => reorder (y,e))

theorem branch_trace (ij : Flag × Flag) (A : Matrix Joint Joint ℂ) :
    (branch ij A).trace = A.trace := by
  let B := U₂ ij * A * (U₂ ij)ᴴ
  have hB : B.trace = A.trace := by
    unfold B
    rw [trace_mul_cycle, U₂_isometry, Matrix.one_mul]
  rw [branch, trace_sum, ← hB]
  change ∑ e : Site, ∑ y : Site, B (reorder (y,e)) (reorder (y,e)) = ∑ x, B x x
  rw [Finset.sum_comm, ← Equiv.sum_comp reorder (fun x => B x x),
    Fintype.sum_prod_type (fun x => B (reorder x) (reorder x))]

theorem branch_smul (ij : Flag × Flag) (a : ℂ) (A : Matrix Joint Joint ℂ) :
    branch ij (a • A) = a • branch ij A := by
  simp only [branch, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  rfl

theorem branch_sum {ι : Type} [Fintype ι] (ij : Flag × Flag) (A : ι → Matrix Joint Joint ℂ) :
    branch ij (∑ i, A i) = ∑ i, branch ij (A i) := by
  simp only [branch, Finset.mul_sum, Finset.sum_mul]
  ext x y
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [sum_comm]

def pair (ρ : State Joint) (ij : Flag × Flag) : State Site where
  mat := branch ij ρ.mat
  psd := posSemidef_sum _ fun e _ =>
    (ρ.psd.mul_mul_conjTranspose_same (U₂ ij)).submatrix (fun y => reorder (y,e))
  tr_one := by rw [branch_trace, ρ.tr_one]

def amp (w : Site) (x : Joint) : ℂ := message w.1 w.2 x.1 x.2

theorem word_normalized (w : Site) :
    (vecMulVec (amp w) (star (amp w))).trace = 1 := by
  have h := congrArg Matrix.trace (message_maximally_entangled w.1 w.2)
  rw [trace_smul, trace_one, Fintype.card_prod, ZMod.card, smul_eq_mul] at h
  norm_num at h
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [diag_apply, vecMulVec_apply, Pi.star_apply, amp]
  rw [Matrix.trace] at h
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply] at h
  simpa only [mul_comm] using h

/-- Equation (15) including the density matrix and trace-one proof. -/
def word (w : Site) : State Joint where
  mat := vecMulVec (amp w) (star (amp w))
  psd := posSemidef_vecMulVec_self_star _
  tr_one := word_normalized w

theorem word_entry (w : Site) (x y : Joint) :
    (word w).mat x y = amp w x * star (amp w y) := rfl

end FiveQubit.Gates
