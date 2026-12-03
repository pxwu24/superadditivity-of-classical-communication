import TensorChannel

open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix Finset
namespace QECC.Tensor
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

private theorem weight_nonneg (s : TestIndex I N) : 0 ≤ testWeight s := by
  cases s <;> simp [testWeight]

/-- Completeness of the code test, uniform errors, and maximally mixed replacement. -/
theorem test_complete (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) :
    ∑ s, testWeight s • ((testOperator U P s)ᴴ * testOperator U P s) = 1 := by
  let Q := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hqq : Q*Q = Q := by simp [Q, sub_mul, mul_sub, hpp]
  have hacc (i : I) : (U i * P)ᴴ * (U i * P) = P := by
    rw [Matrix.conjTranspose_mul, hP.eq, ← Matrix.mul_assoc _ (U i) P,
      Matrix.mul_assoc P, hU, Matrix.mul_one, hpp]
  have hrej (a b : N) : (Matrix.single a b 1 * Q)ᴴ * (Matrix.single a b 1 * Q) =
      Q * Matrix.single b b 1 * Q := by
    rw [Matrix.conjTranspose_mul, hQ.eq, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc _ (Matrix.single a b 1) Q, Matrix.mul_assoc Q,
      Matrix.single_mul_single_same, one_mul]
  have hnk : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkk : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [testOperator, testWeight, hacc, show 1-P=Q from rfl, hrej, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one, hqq,
    Finset.sum_const, Finset.card_univ]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnk, inv_mul_cancel₀ hkk,
    one_smul, Q, add_sub_cancel]

private theorem map_conj_complete {L : Type*} [Fintype L] (K : L → Matrix N N ℂ) (w : L → ℝ)
    (h : ∑ i, w i • ((K i)ᴴ * K i) = 1) :
    ∑ i, w i • ((K i).map star)ᴴ * (K i).map star = 1 := by
  ext a b
  have ht := congrArg (fun M : Matrix N N ℂ => star (M a b)) h
  simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.real_smul, star_mul, mul_comm, mul_left_comm, mul_assoc,
    Matrix.one_apply, apply_ite] using ht

private theorem kron_complete {L : Type*} [Fintype L] (A B : L → Matrix N N ℂ) (w : L → ℝ)
    (hA : ∑ i, w i • ((A i)ᴴ * A i) = 1) (hB : ∑ i, w i • ((B i)ᴴ * B i) = 1) :
    (∑ i, ∑ j, (w i * w j) • (((B j) ⊗ₖ (A i))ᴴ * ((B j) ⊗ₖ (A i)))) = 1 := by
  have h := congrArg₂ (fun X Y : Matrix N N ℂ => X ⊗ₖ Y) hB hA
  rw [Matrix.one_kronecker_one] at h
  rw [← h]
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem twoTest_density (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I)
    (ρ : Matrix (N × N) (N × N) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (twoTestChannel U P ρ).PosSemidef ∧ (twoTestChannel U P ρ).trace = 1 := by
  let K := testOperator U P
  let w : TestIndex I N → ℝ := testWeight
  have hK : ∑ s, w s • ((K s)ᴴ * K s) = 1 := test_complete U hU P hP hpp hn hk
  have hbar : ∑ s, w s • (((K s).map star)ᴴ * (K s).map star) = 1 := by
    simpa [Matrix.smul_mul] using map_conj_complete K w hK
  have hprod := kron_complete K (fun s => (K s).map star) w hK hbar
  constructor
  · exact Matrix.posSemidef_sum univ (fun s _ => Matrix.posSemidef_sum univ fun t _ =>
      (hρ.mul_mul_conjTranspose_same _).smul (mul_nonneg (weight_nonneg s) (weight_nonneg t)))
  · have ht' := congrArg (fun X : Matrix (N × N) (N × N) ℂ => (X * ρ).trace) hprod
    simp only [Matrix.one_mul, ht, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul] at ht'
    simp only [twoTestChannel, Matrix.trace_sum, Matrix.trace_smul]
    simp_rw [Matrix.trace_mul_cycle _ ρ _]
    exact ht'

/-- Actual two-use minimum output entropy over all input density matrices. -/
def twoTestMinimum (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) : ℝ :=
  sInf (Set.range fun a : {ρ : Matrix (N × N) (N × N) ℂ // ρ.PosSemidef ∧ ρ.trace=1} =>
    vonNeumannEntropy (twoTestChannel U P a.val) (twoTest_density U hU P hP hpp hn hk
      a.val a.property.1 a.property.2).1.1)

theorem twoTest_minimum_bound (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P * P = P) (d : ℝ)
    (ht : P.trace = (d : ℂ)) (hd : 0 < d)
    (hn : 0 < Fintype.card N) (hk : 2 ≤ Fintype.card I)
    (hr : 1 / (Fintype.card I : ℝ) ≤ d / Fintype.card N) :
    let k : ℝ := Fintype.card I
    let r := d / Fintype.card N
    twoTestMinimum U hU P hP hpp hn (by omega) ≤ 2 * Real.log k -
        (r * Real.log (r/(1/k)) + (1-r) * Real.log ((1-r)/(1-1/k)))/k := by
  obtain ⟨hρ, hbound⟩ := twoTestChannel_bell_entropy U hU P hP hpp d ht hd hn hk hr
  refine le_trans (csInf_le ?_ ?_) hbound
  · refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hout := twoTest_density U hU P hP hpp hn (by omega) a.val a.property.1 a.property.2
    exact vonNeumannEntropy_nonneg_of_posSemidef_trace_one hout.1 hout.2
  · exact ⟨⟨bellDensity P d, bellDensity_isState P hP hpp hd ht⟩, rfl⟩

#print axioms twoTest_minimum_bound
end
end QECC.Tensor
