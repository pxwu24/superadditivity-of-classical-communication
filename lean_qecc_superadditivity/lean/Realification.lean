module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The real block representation and the fixed unitary from the circuit. -/
@[expose] public section
open Matrix Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local simp] Matrix.fromBlocks_apply₁₁ Matrix.fromBlocks_apply₁₂
  Matrix.fromBlocks_apply₂₁ Matrix.fromBlocks_apply₂₂

def realify (A : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fromBlocks (fun i j => ((A i j).re : ℂ)) (fun i j => -((A i j).im : ℂ))
    (fun i j => ((A i j).im : ℂ)) (fun i j => ((A i j).re : ℂ))

theorem realify_real (A : Matrix I I ℂ) :
    (realify A).map (starRingEnd ℂ) = realify A := by
  ext (i|i) (j|j) <;> simp [realify, Matrix.fromBlocks, Matrix.map_apply]

theorem realify_one : realify (1 : Matrix I I ℂ) = 1 := by
  ext (i|i) (j|j) <;> by_cases h : i=j <;> simp [realify, Matrix.fromBlocks, Matrix.one_apply, h]

theorem realify_adj (A : Matrix I I ℂ) : realify Aᴴ = (realify A)ᴴ := by
  ext (i|i) (j|j) <;> simp [realify, Matrix.fromBlocks, Matrix.conjTranspose_apply, Complex.star_def]

theorem realify_mul (A B : Matrix I I ℂ) : realify (A*B) = realify A * realify B := by
  ext (i|i) (j|j) <;>
    simp [realify, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_add_neg, Matrix.add_apply,
      Complex.re_sum, Complex.im_sum, Complex.ofReal_sum] <;> ring

theorem realify_average {α : Type*} [Fintype α] (s : ℝ) (Q : α → Matrix I I ℂ) :
    realify (s • ∑ a, Q a) = s • ∑ a, realify (Q a) := by
  ext (i|i) (j|j) <;> simp [realify, Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Finset.sum_neg_distrib]

theorem realify_isometry (Q : Matrix I I ℂ) (hq : Qᴴ*Q=1) :
    (realify Q)ᴴ * realify Q = 1 := by rw [← realify_adj, ← realify_mul, hq, realify_one]

def scalarS : ℝ := (Real.sqrt 2)⁻¹

private theorem scalarS_square : (scalarS : ℂ) * (scalarS : ℂ) = 1/2 := by
  have h : scalarS * scalarS = 1/2 := by
    rw [scalarS, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  rw [← Complex.ofReal_mul, h]
  norm_num

private theorem scalarS_sq : scalarS^2 = 1/2 := by
  rw [scalarS, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

def changeBasis (I : Type*) [Fintype I] [DecidableEq I] : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (scalarS : ℂ) • fromBlocks (1 : Matrix I I ℂ) 1 ((-Complex.I) • 1) (Complex.I • 1)

def blockPair (A B : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ := fromBlocks A 0 0 B

theorem changeBasis_star_mul : (changeBasis I)ᴴ * changeBasis I = 1 := by
  simp only [changeBasis, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalarS_square, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_one, star_neg, Complex.conj_I, neg_neg,
    Matrix.one_mul, Matrix.mul_one, Matrix.fromBlocks_smul, smul_add, smul_smul]
  ext (i|i) (j|j) <;> by_cases h : i=j <;>
    simp [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, h, Complex.I_mul_I] <;> ring_nf <;>
    norm_num [← Complex.ofReal_pow, scalarS_sq, Complex.I_sq]

/-- Simultaneous conjugation by the same K for every complex matrix T. -/
theorem realify_conjugation (A : Matrix I I ℂ) :
    realify A = changeBasis I * blockPair A (A.map (starRingEnd ℂ)) * (changeBasis I)ᴴ := by
  simp only [changeBasis, blockPair, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalarS_square, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_one, star_neg, Complex.conj_I, neg_neg,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    smul_zero, Matrix.fromBlocks_smul]
  ext (i|i) (j|j) <;> apply Complex.ext <;>
    simp [realify, Matrix.fromBlocks, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring_nf <;> norm_num [scalarS_sq] <;> ring

#print axioms changeBasis_star_mul
#print axioms realify_conjugation
end QECReal
