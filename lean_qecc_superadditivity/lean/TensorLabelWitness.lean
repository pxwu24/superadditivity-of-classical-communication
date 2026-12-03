import TensorLabelOutput

/-! Kraus expansion of the channel with output on the label register, and
the common pure-state amplitude matrix at the entangled code input. -/
open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix Finset
namespace QECC.LabelOutput
open QECC.Tensor
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

abbrev LabelIndex (N I : Type*) := N ⊕ (I × N)

def labelKraus (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) :
    LabelIndex N I → Matrix I N ℂ
  | .inl b => fun i x => (U i * P) b x
  | .inr (i,b) => Matrix.single i b (1 : ℂ) * (1-P)

private theorem replace_rect (X : Matrix N N ℂ) :
    ∑ a : I, ∑ b : N, (Matrix.single a b (1 : ℂ)) * X * (Matrix.single a b (1 : ℂ))ᴴ =
      X.trace • (1 : Matrix I I ℂ) := by
  simp_rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, Matrix.diag]
  · have hno (a : I) : ¬ (a=i ∧ a=j) := fun h => hij (h.1.symm.trans h.2)
    simp [Matrix.sum_apply, hij, hno]

theorem labelChannel_kraus (U : I → Matrix N N ℂ) (P X : Matrix N N ℂ)
    (hP : P.IsHermitian) (hpp : P*P=P) :
    labelChannel U P X =
      (Fintype.card I : ℝ)⁻¹ • ∑ z, labelKraus U P z * X * (labelKraus U P z)ᴴ := by
  let Q := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q*Q=Q := by simp [Q, mul_sub, sub_mul, hpp]
  have hacc : (∑ b : N, labelKraus U P (.inl b) * X * (labelKraus U P (.inl b))ᴴ) =
      Matrix.of (fun i j => (U i * (P * X * P) * (U j)ᴴ).trace) := by
    ext i j
    have hassoc : U i * (P * X * P) * (U j)ᴴ = (U i * P) * X * (U j * P)ᴴ := by
      simp [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc]
    simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [hassoc]
    simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, labelKraus]
    rfl
  have hrej (a : I) (b : N) : labelKraus U P (.inr (a,b)) * X * (labelKraus U P (.inr (a,b)))ᴴ =
      Matrix.single a b (1 : ℂ) * (Q * X * Q) * (Matrix.single a b (1 : ℂ))ᴴ := by
    change (Matrix.single a b (1 : ℂ) * Q) * X * (Matrix.single a b (1 : ℂ) * Q)ᴴ = _
    simp [Matrix.conjTranspose_mul, hQ.eq, Matrix.mul_assoc]
  rw [Fintype.sum_sum_type, hacc, Fintype.sum_prod_type]
  simp only [hrej, replace_rect, smul_add, labelChannel]
  rw [Matrix.trace_mul_cycle, hQQ]
  congr 1
  exact smul_comm _ _ _

def labelTensor (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (X : Matrix (N×N) (N×N) ℂ) :=
  ((Fintype.card I : ℝ)^2)⁻¹ • ∑ s : LabelIndex N I, ∑ t : LabelIndex N I,
    let K := (labelKraus U P t).map star ⊗ₖ labelKraus U P s
    K * X * Kᴴ

def bellAmplitudes (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) : Matrix (N×N) (I×I) ℂ :=
  fun z l => (U l.2 * P * (U l.1)ᴴ) z.2 z.1

private theorem code_label_pair (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (hpp : P*P=P) (s t : LabelIndex N I) :
    ((labelKraus U P s) * P * (labelKraus U P t)ᴴ).vec =
      match s,t with
      | .inl b,.inl c => fun l => bellAmplitudes U P (c,b) l
      | _,_ => 0 := by
  let Q := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hz : Q * P = 0 := by simp [Q, sub_mul, hpp]
  have hz' : P * Q = 0 := by simp [Q, mul_sub, hpp]
  cases s with
  | inr ab =>
    rcases ab with ⟨a,b⟩
    cases t <;> simp [labelKraus, show 1-P=Q from rfl, Matrix.mul_assoc (Matrix.single _ _ _) Q P, hz]
  | inl b =>
    cases t with
    | inr ab =>
      rcases ab with ⟨a,c⟩
      change (((labelKraus U P (.inl b) * P) * (Matrix.single a c (1 : ℂ) * Q)ᴴ).vec) = _
      rw [Matrix.conjTranspose_mul, hQ.eq, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ P Q, hz', Matrix.mul_zero, Matrix.zero_mul, Matrix.vec_zero]
    | inl c =>
      funext l
      change ((labelKraus U P (.inl b)) * P * (labelKraus U P (.inl c))ᴴ) l.2 l.1 =
        (U l.2 * P * (U l.1)ᴴ) b c
      have he : U l.2 * P * (U l.1)ᴴ = (U l.2 * P) * P * (U l.1 * P)ᴴ := by
        simp only [Matrix.conjTranspose_mul, hP.eq]
        rw [Matrix.mul_assoc (U l.2) P P, hpp, ← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hpp]
      rw [he]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, labelKraus]
      rfl

theorem labelTensor_bell (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (hpp : P*P=P) (d : ℝ) :
    let V := bellAmplitudes U P
    labelTensor U P (bellDensity P d) =
      ((((Fintype.card I : ℝ)^2*d)⁻¹) • (Vᴴ*V)).map (starRingEnd ℂ) := by
  let V := bellAmplitudes U P
  have hor (K : Matrix (I×I) (N×N) ℂ) :
      K * bellDensity P d * Kᴴ = d⁻¹ • pureOuter (K *ᵥ P.vec) := by
    simp only [bellDensity, Matrix.mul_smul, Matrix.smul_mul, pureOuter, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hv (A B : Matrix I N ℂ) : ((B.map star) ⊗ₖ A) *ᵥ P.vec = (A*P*Bᴴ).vec :=
    Matrix.kronecker_mulVec_vec A P (B.map star)
  simp only [labelTensor, hor, hv, code_label_pair U P hP hpp, Fintype.sum_sum_type,
    pureOuter, star_zero, Matrix.vecMulVec_zero, smul_zero, Finset.sum_const_zero, add_zero,
    ← Finset.smul_sum, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.map_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Complex.real_smul,
    map_mul, map_sum, Complex.conj_ofReal, map_star, star_star]
  rw [Finset.sum_comm]
  congr 1
  · norm_cast; ring
  · apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    simp [Complex.star_def]

theorem physicalTensor_bell (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (hpp : P*P=P) (d : ℝ) :
    let V := bellAmplitudes U P
    twoTestChannel U P (bellDensity P d) = ((Fintype.card I : ℝ)^2*d)⁻¹ • (V*Vᴴ) := by
  rw [twoTestChannel_bell P hP hpp U d]
  congr 1
  ext i j
  simp only [Matrix.sum_apply, pureOuter, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.vec, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, bellAmplitudes]
  rw [Finset.sum_comm]

theorem label_bell_entropy_eq (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (hpp : P*P=P) {d : ℝ} (hd : 0 ≤ d)
    (hA : (labelTensor U P (bellDensity P d)).IsHermitian)
    (hB : (twoTestChannel U P (bellDensity P d)).IsHermitian) :
    vonNeumannEntropy _ hA = vonNeumannEntropy _ hB := by
  have h := same_marginal_entropy (bellAmplitudes U P)
    (show 0 ≤ ((Fintype.card I : ℝ)^2*d)⁻¹ by positivity)
  exact (vonNeumannEntropy_congr (labelTensor_bell U P hP hpp d) _ _).trans
    (h.symm.trans (vonNeumannEntropy_congr (physicalTensor_bell U P hP hpp d).symm _ _))

#print axioms labelChannel_kraus
#print axioms label_bell_entropy_eq

theorem label_bell_upper (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) {d : ℝ}
    (hd : 0 < d) (ht : P.trace = (d : ℂ)) (hn : 0 < Fintype.card N)
    (hk : 2 ≤ Fintype.card I) (hr : 1/(Fintype.card I : ℝ) ≤ d/Fintype.card N) :
    let k : ℝ := Fintype.card I
    let r := d/Fintype.card N
    let X := labelTensor U P (bellDensity P d)
    ∃ h : X.PosSemidef, vonNeumannEntropy X h.1 ≤ 2 * Real.log k -
      (r * Real.log (r/(1/k)) + (1-r) * Real.log ((1-r)/(1-1/k))) / k := by
  dsimp only
  have hx := (bellDensity_isState P hP hpp hd ht).1
  have hA : (labelTensor U P (bellDensity P d)).PosSemidef := by
    unfold labelTensor
    apply Matrix.PosSemidef.smul _ (by positivity)
    apply Matrix.posSemidef_sum
    intro s _
    apply Matrix.posSemidef_sum
    intro t _
    exact hx.mul_mul_conjTranspose_same _
  obtain ⟨hB, hbound⟩ := twoTestChannel_bell_entropy U hU P hP hpp d ht hd hn hk hr
  exact ⟨hA, (label_bell_entropy_eq U P hP hpp hd.le hA.1 hB.1).le.trans hbound⟩

#print axioms label_bell_upper
end
end QECC.LabelOutput
