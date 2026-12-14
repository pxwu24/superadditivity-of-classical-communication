import SingleOrthogonal
import Tensor

/-! The quantitative lower Hamming bound for the defect. -/
open Matrix Finset
open scoped Matrix ComplexOrder BigOperators
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {d n : ℕ} [NeZero d] [NeZero n]

private theorem twice_overlap (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (i j : κ) (hij : i ≠ j)
    (x : Fin d → ℂ) (hx : star x ⬝ᵥ x = 1) :
    2 * Complex.normSq (star x ⬝ᵥ (((E i)ᴴ * E j) *ᵥ x)) ≤ (knillLaflammeDefect E)^2 := by
  let V := errorVectors E x
  let G := Vᴴ * V
  have hrow (a) : 0 ≤ rowOverlap G a := sum_nonneg fun b _ => Complex.normSq_nonneg _
  have hentry (a b : κ) (hab : a ≠ b) : Complex.normSq (G a b) ≤ rowOverlap G a :=
    single_le_sum (fun l (_ : l ∈ univ.erase a) => Complex.normSq_nonneg (G a l)) (by simp [Ne.symm hab])
  have h₁ := hentry i j hij
  have h₂ := hentry j i hij.symm
  have hHerm := (Matrix.posSemidef_conjTranspose_mul_self V).isHermitian.apply j i
  change star (G i j) = G j i at hHerm
  rw [← hHerm] at h₂
  simp only [Complex.star_def, Complex.normSq_conj] at h₂
  have h₃ := Finset.single_le_sum (s := univ.erase i)
    (fun l (_ : l ∈ univ.erase i) => hrow l) (by simp [Ne.symm hij] : j ∈ univ.erase i)
  have h₄ := sum_erase_add univ (rowOverlap G) (mem_univ i)
  rw [← gram_entry]
  change 2 * Complex.normSq (G i j) ≤ _
  apply le_trans _ (deviation_le_defect_sq E hE x hx)
  change 2 * Complex.normSq (G i j) ≤ ∑ l, rowOverlap G l
  linarith

private theorem quadratic_adjoint (M : Physical d) (x : Fin d → ℂ) :
    star x ⬝ᵥ (Mᴴ *ᵥ x) = star (star x ⬝ᵥ (M *ᵥ x)) := by
  have h := Matrix.star_dotProduct (M *ᵥ x) x
  rwa [star_mulVec, ← dotProduct_mulVec] at h

private theorem hermitian_square_trace_bound (H : Physical d) (hH : H.IsHermitian) (t : ℝ)
    (h : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 → (star x ⬝ᵥ (H *ᵥ x)).re^2 ≤ t) :
    (H * H).trace.re ≤ d*t := by
  have ht := hH.trace_cfc_eq_sum_re (fun x : ℝ => id x * id x)
  rw [hH.cfc_mul id id, hH.cfc_id] at ht
  change ((H*H).trace).re = ∑ i, hH.eigenvalues i * hH.eigenvalues i at ht
  rw [ht]
  apply le_trans (Finset.sum_le_sum (s := univ) (g := fun _ : Fin d => t) ?_) (by simp)
  intro a _
  let x := (hH.eigenvectorBasis a : Fin d → ℂ)
  have hhx := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (hH.eigenvectorBasis.orthonormal.1 a)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hhx
  have hval := h x hhx
  have heig : hH.eigenvalues a = (star x ⬝ᵥ (H *ᵥ x)).re := hH.eigenvalues_eq a
  rw [← heig] at hval
  simpa only [pow_two] using hval

private theorem hs_from_quadratic (M : Physical d) (c : ℝ)
    (h : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 →
      2 * Complex.normSq (star x ⬝ᵥ (M *ᵥ x)) ≤ c^2) :
    (Mᴴ * M).trace.re ≤ d * c^2 := by
  let H := M + Mᴴ
  let K := Complex.I • (M - Mᴴ)
  have hH : H.IsHermitian := Matrix.isHermitian_add_transpose_self M
  have hK : K.IsHermitian := by
    change (Complex.I • (M-Mᴴ))ᴴ = _
    change (Complex.I • (M-Mᴴ))ᴴ = Complex.I • (M-Mᴴ)
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
    rw [show Mᴴ-M = -(M-Mᴴ) by abel, neg_smul, smul_neg, neg_neg]
  have bH := hermitian_square_trace_bound H hH (2*c^2) (by
    intro x hx
    have hb := h x hx
    simp only [H, Matrix.add_mulVec, dotProduct_add, quadratic_adjoint, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.normSq_apply] at *
    nlinarith [sq_nonneg (star x ⬝ᵥ (M *ᵥ x)).im])
  have bK := hermitian_square_trace_bound K hK (2*c^2) (by
    intro x hx
    have hb := h x hx
    simp only [K, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub,
      quadratic_adjoint, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.normSq_apply] at *
    nlinarith [sq_nonneg (star x ⬝ᵥ (M *ᵥ x)).re])
  have hK2 : K * K = -((M-Mᴴ)*(M-Mᴴ)) := by
    simp [K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hh : H*H+K*K = (M*Mᴴ + Mᴴ*M) + (M*Mᴴ + Mᴴ*M) := by
    rw [hK2]
    dsimp [H]
    noncomm_ring
  have ht := congrArg (fun A : Physical d => A.trace.re) hh
  simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_mul_comm M Mᴴ] at ht
  nlinarith only [bH, bK, ht]

/-- Proposition 1(3) for the errors restricted to an orthonormal code basis. -/
theorem quantitative_hamming_bound (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (hk : 2 ≤ Fintype.card κ) :
    ((Fintype.card κ : ℝ) * ((d : ℝ)/n) - 1) / ((Fintype.card κ : ℝ)-1) ≤
      (knillLaflammeDefect E)^2 := by
  let P := fun i => E i * (E i)ᴴ
  let C := knillLaflammeDefect E
  have htr (i) : (P i).trace.re = d := by
    simp only [P, Matrix.trace_mul_comm (E i), hE, trace_one, Fintype.card_fin, Complex.natCast_re]
  have hPH (i) : (P i).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose (E i)).isHermitian
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hb := QECC.Tensor.bell_overlap_ge_rate P (d : ℝ) hd (by simpa using hn)
    (Fintype.card_pos (α := κ)) hPH htr
  have hdiag (i) : (P i * P i).trace.re = d := by
    have hh : P i * P i = P i := by
      dsimp [P]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E i)ᴴ (E i), hE, Matrix.one_mul]
    rw [hh, htr]
  have hoff (i j) (hij : i ≠ j) : (P i * P j).trace.re ≤ d*C^2 := by
    have hh := hs_from_quadratic ((E i)ᴴ * E j) C (twice_overlap E hE i j hij)
    have he : (P i * P j).trace = ((((E i)ᴴ * E j)ᴴ) * ((E i)ᴴ * E j)).trace := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E i)ᴴ (E j), ← Matrix.mul_assoc,
        Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rwa [he]
  let k : ℝ := Fintype.card κ
  have hk1 : 1 < k := by dsimp [k]; exact_mod_cast (by omega : 1 < Fintype.card κ)
  have ht (i) : (∑ j, (P i * P j).trace.re) ≤ (d : ℝ) + (k-1)*d*C^2 := by
    rw [← sum_erase_add univ (fun j => (P i*P j).trace.re) (mem_univ i), hdiag]
    have he := sum_le_sum (s := univ.erase i) fun j hj => hoff i j (ne_of_mem_erase hj).symm
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega)] at he
    simp only [Nat.cast_one] at he
    change _ ≤ (k-1)*_ at he
    linarith
  have ht' := Finset.sum_le_sum (s := univ) fun i _ => ht i
  simp only [sum_const, card_univ, nsmul_eq_mul] at ht'
  simp only [Fintype.card_fin] at hb
  change (d:ℝ)/n ≤ _ / (k^2*d) at hb
  have hb' := (le_div_iff₀ (by positivity : 0 < k^2*(d:ℝ))).mp hb
  change (k*((d:ℝ)/n)-1)/(k-1) ≤ C^2
  apply (div_le_iff₀ (by linarith : 0 < k-1)).mpr
  apply (mul_le_mul_iff_of_pos_left (show 0 < k*(d:ℝ) by positivity)).mp
  change _ ≤ k * _ at ht'
  nlinarith only [hb'.trans ht']

#print axioms quantitative_hamming_bound
end QECVerification
