import FiveQubit.Pair
import Mathlib.Tactic.Abel

/-! The reset of Eq. (8) in Kraus form, and its tensor square.
The index none accepts the code. Each of the other Kraus operators
projects onto the orthogonal complement and prepares the ground state. -/
noncomputable section
namespace FiveQubit.Gates

open Matrix Finset
open scoped Kronecker ComplexOrder

abbrev Five := Fin 32
abbrev ResetIndex := Option Five
abbrev Ten := Five × Five

def rejected : Matrix Five Five ℂ := 1 - embed * embedᴴ

theorem rejected_herm : rejectedᴴ = rejected := by simp [rejected]

theorem rejected_embed : rejected * embed = 0 := by
  rw [rejected, Matrix.sub_mul, Matrix.mul_assoc, embed_isometry,
    Matrix.one_mul, Matrix.mul_one, sub_self]

theorem rejected_sq : rejected * rejected = rejected := by
  conv => lhs; rhs; unfold rejected
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, rejected_embed,
    Matrix.zero_mul, sub_zero]

def resetK : ResetIndex → Matrix Site Five ℂ
  | none => embedᴴ
  | some k => Matrix.single ((0,0) : Site) k (1 : ℂ) * rejected

theorem resetK_complete : ∑ i, (resetK i)ᴴ * resetK i = 1 := by
  rw [Fintype.sum_option]
  have elem (k : Five) : (resetK (some k))ᴴ * resetK (some k) =
      rejected * Matrix.single k k 1 * rejected := by
    simp only [resetK, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      rejected_herm, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc rejected, Matrix.single_mul_single_same, one_mul]
  simp only [elem, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one,
    Matrix.mul_one, rejected_sq]
  simp only [resetK, Matrix.conjTranspose_conjTranspose, rejected]
  abel

theorem resetK_apply (ρ : Matrix Five Five ℂ) :
    ∑ i, resetK i * ρ * (resetK i)ᴴ = reset ρ := by
  have ground_single : ground = Matrix.single (0,0) (0,0) 1 := by
    ext i j
    simp [ground, Matrix.single, eq_comm]
  have elem (k : Five) : resetK (some k) * ρ * (resetK (some k))ᴴ =
      (rejected * ρ * rejected) k k • ground := by
    simp only [resetK, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      rejected_herm, ground_single, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [Matrix.mul_assoc (Matrix.single ((0,0) : Site) k (1 : ℂ)), ← Matrix.mul_assoc,
      Matrix.mul_assoc (Matrix.single ((0,0) : Site) k (1 : ℂ)), Matrix.single_mul_mul_single,
      one_mul, mul_one]
  rw [Fintype.sum_option]
  simp only [elem, ← Finset.sum_smul]
  simp only [resetK, Matrix.conjTranspose_conjTranspose]
  have ht : ∑ k, (rejected * ρ * rejected) k k = Matrix.trace (rejected * ρ) := by
    change Matrix.trace (rejected * ρ * rejected) = _
    rw [Matrix.trace_mul_cycle, rejected_sq]
  rw [ht]
  rfl

/-- Kraus operators for independent resets on the two registers. -/
def resetK₂ (ij : ResetIndex × ResetIndex) : Matrix Joint Ten ℂ :=
  resetK ij.1 ⊗ₖ resetK ij.2

theorem resetK₂_complete : ∑ ij, (resetK₂ ij)ᴴ * resetK₂ ij = 1 := by
  have h : (∑ i, (resetK i)ᴴ * resetK i) ⊗ₖ (∑ j, (resetK j)ᴴ * resetK j) =
      (1 : Matrix Ten Ten ℂ) := by rw [resetK_complete, one_kronecker_one]
  rw [← h, Fintype.sum_prod_type]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, resetK₂, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

def reset₂ (ρ : State Ten) : State Joint where
  mat := ∑ ij, resetK₂ ij * ρ.mat * (resetK₂ ij)ᴴ
  psd := posSemidef_sum _ fun ij _ => ρ.psd.mul_mul_conjTranspose_same (resetK₂ ij)
  tr_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (resetK₂ _) ρ.mat]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, resetK₂_complete, Matrix.one_mul, ρ.tr_one]

def embed₂ : Matrix Ten Joint ℂ := embed ⊗ₖ embed

theorem embed₂_isometry : embed₂ᴴ * embed₂ = 1 := by
  rw [embed₂, conjTranspose_kronecker, ← mul_kronecker_mul, embed_isometry,
    one_kronecker_one]

def encode₂ (ρ : State Joint) : State Ten := State.encode embed₂ embed₂_isometry ρ

private theorem resetK_embed (i : ResetIndex) :
    resetK i * embed = if i = none then 1 else 0 := by
  cases i with
  | none => simp [resetK, embed_isometry]
  | some k => simp [resetK, Matrix.mul_assoc, rejected_embed]

private theorem resetK₂_embed₂ (ij : ResetIndex × ResetIndex) :
    resetK₂ ij * embed₂ = if ij = (none,none) then 1 else 0 := by
  rcases ij with ⟨i,j⟩
  rw [resetK₂, embed₂, ← mul_kronecker_mul, resetK_embed, resetK_embed]
  cases i <;> cases j <;> simp

/-- The two-use reset is onto, even for entangled inputs. -/
theorem reset₂_encode₂ (ρ : State Joint) : reset₂ (encode₂ ρ) = ρ := by
  apply State.ext
  have h (ij : ResetIndex × ResetIndex) :
      resetK₂ ij * (embed₂ * ρ.mat * embed₂ᴴ) * (resetK₂ ij)ᴴ =
        if ij = (none,none) then ρ.mat else 0 := by
    rw [Matrix.mul_assoc (resetK₂ ij), Matrix.mul_assoc (embed₂ * ρ.mat),
      ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      resetK₂_embed₂]
    split <;> simp
  change ∑ ij, resetK₂ ij * (embed₂ * ρ.mat * embed₂ᴴ) * (resetK₂ ij)ᴴ = _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end FiveQubit.Gates

