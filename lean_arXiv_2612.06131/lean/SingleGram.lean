import Single
import QICLean.Analysis.Entropy
import Mathlib.Tactic.Ring

/-! The passage from a concrete equiprobable collection of pure error images to
the spectral deviation constraints of the one-use entropy estimates. -/
open scoped Matrix MatrixOrder ComplexOrder BigOperators

namespace QECVerification

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

private theorem square_trace {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    ∑ i, (h.eigenvalues i)^2 = ((A * A).trace).re := by
  have h₂ : h.cfc (fun x : ℝ => id x * id x) = A * A := by rw [h.cfc_mul, h.cfc_id]
  have ht := h.trace_cfc_eq_sum_re (fun x : ℝ => id x * id x)
  rw [h₂] at ht
  simpa [pow_two] using ht.symm

private theorem gram_square_trace {G : Matrix ι ι ℂ} (hg : G.IsHermitian)
    (hd : ∀ i, G i i = 1) :
    ((G * G).trace).re = (Fintype.card ι : ℝ) + ∑ i, rowOverlap G i := by
  have hdiag (i : ι) : ((G * G) i i).re = 1 + rowOverlap G i := by
    simp only [Matrix.mul_apply, Complex.re_sum]
    have hentry (j : ι) : (G i j * G j i).re = Complex.normSq (G i j) := by
      rw [← hg.apply i j]
      simp [Complex.normSq_apply]
    simp_rw [hentry]
    simp [rowOverlap, hd]
  simp [Matrix.trace, Matrix.diag, Complex.re_sum, hdiag, Finset.sum_add_distrib]

/-- The `i`th column of `V` is the state after error `i`. The matrix on the left
in the entropy equality is the physical output, whose dimension can differ
from the number of errors. -/
theorem codeword_spectrum [Nonempty ι] (V : Matrix ν ι ℂ)
    (hd : ∀ i, (Vᴴ * V) i i = 1) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ 1 + z i) ∧ (∑ i, z i = 0) ∧
      (∑ i, (z i)^2 = ∑ i, rowOverlap (Vᴴ * V) i) ∧
      (∀ h, vonNeumannEntropy ((Fintype.card ι : ℝ)⁻¹ • (V * Vᴴ)) h =
        ∑ i, Real.negMulLog ((1 + z i) / Fintype.card ι)) := by
  let k : ℝ := Fintype.card ι
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := ι)
  let G := Vᴴ * V
  have hg : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  let A := k⁻¹ • G
  have ha : A.PosSemidef := hg.smul (inv_nonneg.mpr hk.le)
  let p := ha.isHermitian.eigenvalues
  have htrG : G.trace = (k : ℂ) := by simp [G, k, Matrix.trace, Matrix.diag, hd]
  have htrA : A.trace = 1 := by
    simp [A, Matrix.trace_smul, htrG, Complex.real_smul, hk.ne']
  have hp : ∑ i, p i = 1 := posSemidef_trace_one_eigenvalues_sum_one ha htrA
  have h₂ : ∑ i, (p i)^2 = k⁻¹ * k⁻¹ * (k + ∑ i, rowOverlap G i) := by
    rw [show ∑ i, (p i)^2 = ((A * A).trace).re from square_trace ha.isHermitian]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [gram_square_trace hg.isHermitian hd]
    ring
  refine ⟨fun i => k * p i - 1, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := mul_nonneg hk.le (ha.eigenvalues_nonneg i)
    dsimp [p] at *
    linarith
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    simp [k]
  · have hpw (i : ι) : (k * p i - 1)^2 = k^2*(p i)^2 - 2*k*p i + 1 := by ring
    simp_rw [hpw]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp, h₂]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change k ^ 2 * (k⁻¹ * k⁻¹ * _) - 2 * k + k = _
    field_simp
    ring
  · intro h
    have hAB : ((k⁻¹ • V) * Vᴴ).IsHermitian := by simpa only [Matrix.smul_mul, k] using h
    have hBA : (Vᴴ * (k⁻¹ • V)).IsHermitian := by simpa only [Matrix.mul_smul, A, G] using ha.isHermitian
    have hswap := vonNeumannEntropy_mul_comm (k⁻¹ • V) Vᴴ hAB hBA
    have he : vonNeumannEntropy (k⁻¹ • (V * Vᴴ)) h = vonNeumannEntropy A ha.isHermitian := by
      simpa only [Matrix.smul_mul, Matrix.mul_smul, A, G] using hswap
    rw [he]
    unfold vonNeumannEntropy
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change p i = (1 + (k * p i - 1)) / k
    field_simp
    ring

#print axioms codeword_spectrum

end QECVerification
