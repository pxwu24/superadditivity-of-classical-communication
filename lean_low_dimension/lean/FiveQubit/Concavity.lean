import FiveQubit.State
import Mathlib.Analysis.Convex.Jensen

/-!
# Concavity of the von Neumann entropy

In any orthonormal basis the diagonal of a state is a doubly stochastic
image of its spectrum. Use scalar Jensen first for this map, then for
the mixture in the eigenbasis of its average.
-/

open Matrix Finset Real Unitary
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace FiveQubit.State

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The probability of measurement outcome i in the basis of U. -/
def prob (U : Matrix.unitaryGroup I ℂ) (ρ : State I) (i : I) : ℝ :=
  ((conjStarAlgAut ℂ _ (star U) ρ.mat) i i).re

/-- A change-of-basis transition probability. -/
def transition (W : Matrix.unitaryGroup I ℂ) (i k : I) : ℝ :=
  Complex.normSq (W i k)

theorem transition_nonneg (W : Matrix.unitaryGroup I ℂ) (i k : I) :
    0 ≤ transition W i k := Complex.normSq_nonneg _

theorem transition_row (W : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ k, transition W i k = 1 := by
  have h := congrArg (fun A : Matrix I I ℂ => (A i i).re) (coe_mul_star_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, one_apply_eq,
    Complex.one_re, transition] using h

theorem transition_col (W : Matrix.unitaryGroup I ℂ) (k : I) :
    ∑ i, transition W i k = 1 := by
  have h := congrArg (fun A : Matrix I I ℂ => (A k k).re) (coe_star_mul_self W)
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re, one_apply_eq,
    Complex.one_re, transition] using h

theorem prob_eigenbasis (ρ : State I) (i : I) :
    prob ρ.psd.isHermitian.eigenvectorUnitary ρ i = ρ.eig i := by
  unfold prob
  rw [ρ.psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_apply_eq]
  rfl

theorem prob_spectral (U : Matrix.unitaryGroup I ℂ) (ρ : State I) (i : I) :
    prob U ρ i =
    ∑ k, transition (star U * ρ.psd.isHermitian.eigenvectorUnitary) i k * ρ.eig k := by
  unfold prob
  conv_lhs =>
    rw [ρ.psd.isHermitian.spectral_theorem, ← conjStarAlgAut_mul_apply, conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_right_comm, Complex.mul_conj]
  rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem prob_nonneg (U : Matrix.unitaryGroup I ℂ) (ρ : State I) (i : I) :
    0 ≤ prob U ρ i := by
  rw [prob_spectral]
  exact sum_nonneg (fun k _ => mul_nonneg (transition_nonneg _ _ _) (ρ.eig_nonneg k))

/-- Projective measurement can only increase entropy. -/
theorem entropy_le_measurement (U : Matrix.unitaryGroup I ℂ) (ρ : State I) :
    ρ.entropy ≤ ∑ i, negMulLog (prob U ρ i) := by
  let W := star U * ρ.psd.isHermitian.eigenvectorUnitary
  calc
    ρ.entropy = ∑ i, ∑ k, transition W i k * negMulLog (ρ.eig k) := by
      rw [sum_comm]
      simp only [← sum_mul, transition_col, one_mul, entropy]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [prob_spectral]
      exact Real.concaveOn_negMulLog.le_map_sum (w := transition W i) (p := ρ.eig)
        (fun k _ => transition_nonneg _ _ _) (transition_row W i) (fun k _ => ρ.eig_nonneg k)

variable {J : Type} [Fintype J]

theorem prob_blend (U : Matrix.unitaryGroup I ℂ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (s : J → State I) (i : I) :
    prob U (blend p hp h1 s) i = ∑ j, p j * prob U (s j) i := by
  simp only [prob, blend, conjStarAlgAut_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
    Complex.re_sum, Complex.smul_re, smul_eq_mul]

/-- Concavity for any finite ensemble, including singular states and zero weights. -/
theorem entropy_blend (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (s : J → State I) :
    (∑ j, p j * (s j).entropy) ≤ (blend p hp h1 s).entropy := by
  let ρ := blend p hp h1 s
  let U := ρ.psd.isHermitian.eigenvectorUnitary
  calc
    _ ≤ ∑ j, p j * ∑ i, negMulLog (prob U (s j) i) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (entropy_le_measurement U (s j)) (hp j)
    _ = ∑ i, ∑ j, p j * negMulLog (prob U (s j) i) := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
    _ ≤ ∑ i, negMulLog (prob U ρ i) := by
      apply sum_le_sum
      intro i _
      dsimp only [ρ]
      rw [prob_blend]
      exact Real.concaveOn_negMulLog.le_map_sum (w := p) (p := fun j => prob U (s j) i)
        (fun j _ => hp j) h1 (fun j _ => prob_nonneg _ _ _)
    _ = ρ.entropy := by simp only [U, prob_eigenbasis, entropy]

end FiveQubit.State

#print axioms FiveQubit.State.entropy_blend

