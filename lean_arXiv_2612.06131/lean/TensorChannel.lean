import TensorWitness

/-! Tensor product of the two code-tested channels in weighted Kraus form. -/
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix Finset
namespace QECC.Tensor
noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
abbrev TestIndex (I N : Type*) := Sum I (N × N)

/-- The displayed coefficients are the squared Kraus normalization factors.
The rejection operators first apply I-P, then the matrix unit |a⟩⟨b|. -/
def testOperator (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) :
    TestIndex I N → Matrix N N ℂ
  | Sum.inl i => U i * P
  | Sum.inr (a,b) => Matrix.single a b 1 * (1-P)

def testWeight : TestIndex I N → ℝ
  | Sum.inl _ => (Fintype.card I : ℝ)⁻¹
  | Sum.inr _ => (Fintype.card N : ℝ)⁻¹

def pureOuter {T : Type*} (y : T → ℂ) : Matrix T T ℂ :=
  Matrix.vecMulVec y (star y)

def twoTestChannel (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (ρ : Matrix (N × N) (N × N) ℂ) : Matrix (N × N) (N × N) ℂ :=
  ∑ s : TestIndex I N, ∑ t : TestIndex I N,
    let K := ((testOperator U P t).map star) ⊗ₖ (testOperator U P s)
    (testWeight s * testWeight t) • (K * ρ * Kᴴ)

def bellDensity (P : Matrix N N ℂ) (d : ℝ) := d⁻¹ • pureOuter P.vec

theorem bellDensity_isState (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P)
    {d : ℝ} (hd : 0 < d) (ht : P.trace = (d : ℂ)) :
    (bellDensity P d).PosSemidef ∧ (bellDensity P d).trace = 1 := by
  constructor
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr hd.le)
  · rw [bellDensity, Matrix.trace_smul, pureOuter, Matrix.trace_vecMulVec, dotProduct_comm,
      Matrix.star_vec_dotProduct_vec, hP.eq, hpp, ht, Complex.real_smul]
    norm_cast
    exact inv_mul_cancel₀ hd.ne'

private theorem conjugate_outer {T : Type*} [Fintype T] (K : Matrix T T ℂ) (y : T → ℂ) :
    K * pureOuter y * Kᴴ = pureOuter (K *ᵥ y) := by
  simp only [pureOuter, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem branch_on_bell (A B P : Matrix N N ℂ) (d : ℝ) :
    ((B.map star) ⊗ₖ A) * bellDensity P d * ((B.map star) ⊗ₖ A)ᴴ =
      d⁻¹ • pureOuter (A * P * Bᴴ).vec := by
  rw [bellDensity, Matrix.mul_smul, Matrix.smul_mul, conjugate_outer, bell_error]

private theorem code_compression (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P)
    (U : I → Matrix N N ℂ) (s t : TestIndex I N) :
    testOperator U P s * P * (testOperator U P t)ᴴ =
      match s,t with
      | Sum.inl i, Sum.inl j => U i * P * (U j)ᴴ
      | _,_ => 0 := by
  have hz : (1-P)*P=0 := by simp [sub_mul, hpp]
  have hz' : P*(1-P)=0 := by simp [mul_sub, hpp]
  cases s with
  | inl i =>
    cases t with
    | inl j => simp [testOperator, Matrix.conjTranspose_mul, hP.eq,
        ← Matrix.mul_assoc, show U i * P * P = U i * P by rw [Matrix.mul_assoc, hpp]]
    | inr ab =>
      rw [testOperator, Matrix.mul_assoc (U i) P P, hpp]
      rcases ab with ⟨a,b⟩
      simp [testOperator, Matrix.conjTranspose_mul, hP.eq, ← Matrix.mul_assoc,
        show U i * P * (1-P) = 0 by rw [Matrix.mul_assoc, hz', Matrix.mul_zero]]
  | inr ab =>
    rcases ab with ⟨a,b⟩
    cases t <;> simp [testOperator, Matrix.mul_assoc (Matrix.single _ _ _) (1-P) P, hz]

/-- The full product Kraus channel evaluated on the normalized Bell input:
the code tests remove every rejected Kraus branch. -/
theorem twoTestChannel_bell (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P)
    (U : I → Matrix N N ℂ) (d : ℝ) :
    twoTestChannel U P (bellDensity P d) =
      ((Fintype.card I : ℝ)^2 * d)⁻¹ •
        ∑ i, ∑ j, pureOuter (U i * P * (U j)ᴴ).vec := by
  simp only [twoTestChannel, branch_on_bell, code_compression P hP hpp U,
    Fintype.sum_sum_type, testWeight, Matrix.vec_zero, pureOuter, star_zero,
    Matrix.vecMulVec_zero, smul_zero, Finset.sum_const_zero, add_zero, zero_add, smul_smul,
    ← Finset.smul_sum]
  congr 1
  ring

private theorem scaledColumns_covariance (A : I → Matrix N N ℂ) (s : ℝ) :
    scaledColumns A s * (scaledColumns A s)ᴴ = s^2 • ∑ i, pureOuter (A i).vec := by
  ext z w
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scaledColumns, star_mul,
    Matrix.smul_apply, Matrix.sum_apply, pureOuter, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem rotatedState_outer (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    {d : ℝ} (hd : 0 < d) (a : OffDiagonal I) :
    rotatedState U P d a = d⁻¹ • pureOuter (U a.1 * P * (U a.2.val)ᴴ).vec := by
  ext v w
  simp only [rotatedState, pureOuter, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    star_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Matrix.smul_apply,
    Complex.real_smul]
  have hs : (((Real.sqrt d)⁻¹ : ℝ) : ℂ)^2 = ((d⁻¹ : ℝ) : ℂ) := by
    norm_cast; rw [inv_pow, Real.sq_sqrt hd.le]
  rw [← hs]
  ring

private theorem split_pairs {R : Type*} [AddCommMonoid R] (f : I → I → R) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ a : OffDiagonal I, f a.1 a.2.val := by
  classical
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) (f i)
  have hd : (default : {j : I // j = i}).val = i := (default : {j : I // j = i}).property
  simpa [hd] using hh.symm

theorem twoTestChannel_bell_entropy (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P) (d : ℝ)
    (ht : P.trace = (d : ℂ)) (hd : 0 < d)
    (hn : 0 < Fintype.card N) (hk : 2 ≤ Fintype.card I)
    (hr : 1 / (Fintype.card I : ℝ) ≤ d / Fintype.card N) :
    let k : ℝ := Fintype.card I
    let r := d / Fintype.card N
    let ρ := twoTestChannel U P (bellDensity P d)
    ∃ hρ : ρ.PosSemidef, vonNeumannEntropy ρ hρ.1 ≤ 2 * Real.log k -
        (r * Real.log (r/(1/k)) + (1-r) * Real.log ((1-r)/(1-1/k)))/k := by
  have h := code_bell_output_bound U hU P hP hpp d ht hd hn hk hr
  dsimp only at h ⊢
  rw [twoTestChannel_bell P hP hpp U d, split_pairs, smul_add]
  rw [scaledColumns_covariance, inv_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hd.le)] at h
  simp only [rotatedState_outer U P hd, smul_smul, ← Finset.smul_sum] at h
  have hscale : ((Fintype.card I : ℝ)^2 * d)⁻¹ =
      (Fintype.card I : ℝ)⁻¹ * ((Fintype.card I : ℝ) * d)⁻¹ := by ring
  have hscale' : ((Fintype.card I : ℝ)^2 * d)⁻¹ =
      ((Fintype.card I : ℝ)^2)⁻¹ * d⁻¹ := by ring
  convert h using 2 <;> first | rfl | simp only [← hscale, ← hscale']

#print axioms twoTestChannel_bell_entropy
end
end QECC.Tensor
