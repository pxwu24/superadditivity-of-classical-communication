import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Matrix Finset Real
open scoped ComplexOrder
noncomputable section
namespace FiveQubit

/-!
# Entropies of finite quantum outputs

A state consists of a complex positive semidefinite matrix with trace one.
Entropy is defined spectrally.  The flags will be represented by an independent
uniform classical register in the ensemble model.
-/

structure State (I : Type) [Fintype I] where
  mat : Matrix I I ℂ
  psd : mat.PosSemidef
  tr_one : mat.trace = 1

namespace State
variable {I : Type} [Fintype I] [DecidableEq I]

def eig (ρ : State I) : I → ℝ := ρ.psd.isHermitian.eigenvalues

def entropy (ρ : State I) : ℝ := ∑ i, negMulLog (ρ.eig i)

theorem eig_nonneg (ρ : State I) (i : I) : 0 ≤ ρ.eig i :=
  ρ.psd.eigenvalues_nonneg i

theorem eig_sum (ρ : State I) : ∑ i, ρ.eig i = 1 := by
  have h : (∑ i, (ρ.eig i : ℂ)) = 1 :=
    ρ.psd.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.tr_one
  exact_mod_cast h

theorem entropy_nonneg (ρ : State I) : 0 ≤ ρ.entropy := by
  apply sum_nonneg
  intro i hi
  apply negMulLog_nonneg (ρ.eig_nonneg i)
  exact (single_le_sum (f := ρ.eig) (fun j _ => ρ.eig_nonneg j) hi).trans_eq ρ.eig_sum

/-- The dimension bound from the tangent line at the uniform distribution. -/
theorem entropy_le (ρ : State I) (n : ℝ) (hn : 0 < n)
    (hc : (Fintype.card I : ℝ) = n) : ρ.entropy ≤ log n := by
  have point (i : I) : n * negMulLog (ρ.eig i) - ρ.eig i * (n * log n)
      ≤ 1 - n * ρ.eig i := by
    have h := negMulLog_le_one_sub_self (mul_nonneg hn.le (ρ.eig_nonneg i))
    rw [negMulLog_mul] at h
    change ρ.eig i * (-n * log n) + n * negMulLog (ρ.eig i) ≤ _ at h
    linarith
  have h := sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ρ.eig_sum, sum_sub_distrib,
    ← mul_sum, ρ.eig_sum, sum_const, card_univ, nsmul_eq_mul, hc] at h
  unfold entropy
  exact (mul_le_mul_iff_right₀ hn).mp (by linarith)

/-- A normalised multiple of a projection has flat nonzero spectrum.
This uses the eigenvector equation, so a separate rank computation is unnecessary. -/
theorem entropy_of_scaled_projection (ρ : State I) (k : ℝ) (hk : 0 < k)
    (hp : k • (ρ.mat * ρ.mat) = ρ.mat) : ρ.entropy = log k := by
  have point (i : I) : negMulLog (ρ.eig i) = ρ.eig i * log k := by
    let v : I → ℂ := ⇑(ρ.psd.isHermitian.eigenvectorBasis i)
    have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <|
      ρ.psd.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    have he : ρ.mat *ᵥ v = ρ.eig i • v := ρ.psd.isHermitian.mulVec_eigenvectorBasis i
    have h := congrArg (fun A : Matrix I I ℂ => A *ᵥ v) hp
    change (k • (ρ.mat * ρ.mat)) *ᵥ v = ρ.mat *ᵥ v at h
    rw [smul_mulVec, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, smul_smul] at h
    have hval : k * ρ.eig i * ρ.eig i = ρ.eig i := smul_left_injective ℝ hv h
    by_cases hz : ρ.eig i = 0
    · simp [hz]
    have heq : ρ.eig i = k⁻¹ := by
      have h1 : k * ρ.eig i = 1 := mul_right_cancel₀ hz (by linarith)
      field_simp
      linarith
    simp only [heq, negMulLog_def, log_inv]
    ring
  simp_rw [entropy, point, ← sum_mul, eig_sum, one_mul]

def mixed (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : State I where
  mat := (Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℂ)
  psd := Matrix.PosSemidef.one.smul (by positivity)
  tr_one := by
    rw [trace_smul, trace_one, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

theorem mixed_entropy [Nonempty I] :
    (mixed I).entropy = log (Fintype.card I : ℝ) := by
  apply entropy_of_scaled_projection _ _ (by positivity)
  change (Fintype.card I : ℝ) • (((Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℂ)) *
    ((Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℂ))) = _
  rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rfl


/-- The matrix average of an ensemble. -/
def blend {J : Type} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (s : J → State I) : State I where
  mat := ∑ j, p j • (s j).mat
  psd := posSemidef_sum _ (fun j _ => (s j).psd.smul (hp j))
  tr_one := by
    simp only [trace_sum, trace_smul, State.tr_one, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, h1, Complex.ofReal_one]

omit [DecidableEq I] in
@[ext]
theorem ext {ρ σ : State I} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ
  cases σ
  congr

/-- The trace over the last tensor factor, expressed as a sum of principal submatrices. -/
def keep {J : Type} [Fintype J] (ρ : State (I × J)) : State I where
  mat := ∑ j : J, ρ.mat.submatrix (fun i => (i,j)) (fun i => (i,j))
  psd := posSemidef_sum _ (fun j _ => ρ.psd.submatrix _)
  tr_one := by
    rw [trace_sum]
    simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
    rw [sum_comm]
    have h := ρ.tr_one
    rw [Matrix.trace, Fintype.sum_prod_type] at h
    exact h

/-- Conjugation by an isometry, allowing different input and output dimensions. -/
def encode {J : Type} [Fintype J] (U : Matrix J I ℂ) (hu : Uᴴ * U = 1)
    (ρ : State I) : State J where
  mat := U * ρ.mat * Uᴴ
  psd := ρ.psd.mul_mul_conjTranspose_same U
  tr_one := by rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, ρ.tr_one]

end State
end FiveQubit
