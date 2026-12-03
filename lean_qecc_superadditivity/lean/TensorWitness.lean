import TensorMixing

/-! Link the explicit conjugated projections to the Rayleigh witness. -/
open scoped Matrix ComplexOrder BigOperators
open Matrix Finset
namespace QECC.Tensor

variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

noncomputable def scaledColumns (P : I → Matrix N N ℂ) (s : ℝ) : Matrix (N × N) I ℂ :=
  fun z i => (s : ℂ) * (P i).vec z

theorem scaledColumns_gram (P : I → Matrix N N ℂ) (s : ℝ) (i j : I) :
    ((scaledColumns P s)ᴴ * scaledColumns P s) i j =
      ((s^2 : ℝ) : ℂ) * ((P i)ᴴ * P j).trace := by
  rw [← Matrix.star_vec_dotProduct_vec, Matrix.mul_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp [scaledColumns, Matrix.conjTranspose_apply, pow_two]
  ring

theorem uniform_test (A : Matrix I I ℂ) (t : ℝ) :
    (star (fun _ : I => (t : ℂ)) ⬝ᵥ (A *ᵥ (fun _ : I => (t : ℂ)))).re =
      t^2 * ∑ i, ∑ j, (A i j).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem uniform_test_norm (t : ℝ) (ht : (Fintype.card I : ℝ) * t^2 = 1) :
    star (fun _ : I => (t : ℂ)) ⬝ᵥ (fun _ : I => (t : ℂ)) = 1 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← sq]
  exact_mod_cast ht

theorem rotated_norm_trace (U V P : Matrix N N ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hP : P.IsHermitian) (hpp : P * P = P) :
    ((U * P * Vᴴ)ᴴ * (U * P * Vᴴ)).trace = P.trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq]
  calc
    _ = (V * (P * (Uᴴ * U) * P) * Vᴴ).trace := by simp [Matrix.mul_assoc]
    _ = P.trace := by rw [hU, Matrix.mul_one, hpp, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- For these columns the k-dimensional Gram state has trace one and its uniform
Rayleigh test attains at least d/n. These are the two spectral hypotheses of
`two_use_of_gram_witness`. -/
theorem code_gram_witness (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P) (d : ℝ)
    (ht : P.trace = (d : ℂ)) (hd : 0 < d)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) :
    let k : ℝ := Fintype.card I
    let V := scaledColumns (fun i => U i * P * (U i)ᴴ) (Real.sqrt (k*d))⁻¹
    let x := fun _ : I => (((Real.sqrt k)⁻¹ : ℝ) : ℂ)
    (V * Vᴴ).trace = 1 ∧ star x ⬝ᵥ x = 1 ∧
      d / Fintype.card N ≤ (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re := by
  classical
  let k : ℝ := Fintype.card I
  let s := (Real.sqrt (k*d))⁻¹
  let t := (Real.sqrt k)⁻¹
  let Q := fun i => U i * P * (U i)ᴴ
  let V := scaledColumns Q s
  change (V * Vᴴ).trace = 1 ∧ _ ∧ _
  have hk' : 0 < k := by dsimp [k]; exact_mod_cast hk
  have hs : s^2 = (k*d)⁻¹ := by simp [s, inv_pow, Real.sq_sqrt (mul_nonneg hk'.le hd.le)]
  have ht' : t^2 = k⁻¹ := by simp [t, inv_pow, Real.sq_sqrt hk'.le]
  have hQ (i : I) : (Q i).IsHermitian := by
    unfold Q Matrix.IsHermitian
    simp [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc]
  have hg (i j : I) : (Vᴴ * V) i j = ((s^2 : ℝ) : ℂ) * ((Q i)ᴴ * Q j).trace :=
    scaledColumns_gram Q s i j
  constructor
  · rw [Matrix.trace_mul_comm, Matrix.trace]
    have hii (i : I) : ((Vᴴ * V).diag i) = (k⁻¹ : ℝ) := by
      rw [Matrix.diag_apply, hg, hs]
      rw [rotated_norm_trace _ _ P (hU i) (hU i) hP hpp, ht]
      norm_cast
      field_simp
    simp only [hii, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (k : ℂ) * ((k⁻¹ : ℝ) : ℂ) = 1
    exact_mod_cast mul_inv_cancel₀ hk'.ne'
  refine ⟨uniform_test_norm t (by rw [ht']; exact mul_inv_cancel₀ hk'.ne'), ?_⟩
  change d / Fintype.card N ≤
    (star (fun _ : I => (t : ℂ)) ⬝ᵥ ((Vᴴ * V) *ᵥ (fun _ : I => (t : ℂ)))).re
  rw [uniform_test, ht']
  simp only [hg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hs, (hQ _).eq, ← Finset.mul_sum]
  have lower := bell_overlap_of_unitaries U hU P hP d hd
    (by rw [ht, Complex.ofReal_re]) hn hk
  refine lower.trans_eq ?_
  change (∑ i, ∑ j, (Q i * Q j).trace.re) / (k^2*d) =
    k⁻¹ * ((k*d)⁻¹ * ∑ i, ∑ j, (Q i * Q j).trace.re)
  field_simp

#print axioms code_gram_witness

abbrev OffDiagonal (I : Type*) := (i : I) × {j : I // j ≠ i}

theorem card_offDiagonal : Fintype.card (OffDiagonal I) =
    Fintype.card I * (Fintype.card I - 1) := by
  classical
  rw [show Fintype.card (OffDiagonal I) = ∑ i : I, Fintype.card {j : I // j ≠ i}
    from Fintype.card_sigma]
  simp [Fintype.card_subtype_compl]

noncomputable def rotatedState (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (d : ℝ) (a : OffDiagonal I) : Matrix (N × N) (N × N) ℂ :=
  let y := (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • (U a.1 * P * (U a.2.val)ᴴ).vec
  Matrix.vecMulVec y (star y)

theorem rotatedState_trace (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P) (d : ℝ)
    (ht : P.trace = (d : ℂ)) (hd : 0 < d) (a : OffDiagonal I) :
    (rotatedState U P d a).trace = 1 := by
  rw [rotatedState, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [star_smul, smul_dotProduct, dotProduct_smul, Matrix.star_vec_dotProduct_vec,
    rotated_norm_trace _ _ _ (hU _) (hU _) hP hpp, ht]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  norm_cast
  field_simp
  exact (Real.sq_sqrt hd.le).symm

/-- Entropy upper bound for the grouped output ensemble on the vectorized
code projection, with its diagonal block and every off-diagonal pure state given
as functions of U and P. The norm test, spectrum and mixing bound are derived. -/
theorem code_bell_output_bound (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P) (d : ℝ)
    (ht : P.trace = (d : ℂ)) (hd : 0 < d)
    (hn : 0 < Fintype.card N) (hk : 2 ≤ Fintype.card I)
    (hr : 1 / (Fintype.card I : ℝ) ≤ d / Fintype.card N) :
    let k : ℝ := Fintype.card I
    let r := d / Fintype.card N
    let V := scaledColumns (fun i => U i * P * (U i)ᴴ) (Real.sqrt (k*d))⁻¹
    let ρ := k⁻¹ • (V * Vᴴ) + ∑ j : OffDiagonal I, (k^2)⁻¹ • rotatedState U P d j
    ∃ hρ : ρ.PosSemidef, vonNeumannEntropy ρ hρ.1 ≤ 2 * Real.log k -
        (r * Real.log (r/(1/k)) + (1-r) * Real.log ((1-r)/(1-1/k)))/k := by
  dsimp only
  obtain ⟨htV, hx, hw⟩ := code_gram_witness U hU P hP hpp d ht hd hn (by omega)
  have hρ (j : OffDiagonal I) : (rotatedState U P d j).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have hrank (j : OffDiagonal I) : (rotatedState U P d j).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le _ _
  have h := two_use_of_gram_witness hk card_offDiagonal _ htV _ hρ
    (rotatedState_trace U hU P hP hpp d ht hd) hrank _ hx hr hw
  exact ⟨(Matrix.posSemidef_self_mul_conjTranspose _ |>.smul (by positivity)).add
    (Matrix.posSemidef_sum univ (fun j _ => (hρ j).smul (by positivity))), h⟩

#print axioms code_bell_output_bound
end QECC.Tensor
