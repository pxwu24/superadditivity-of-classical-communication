import TensorLabelMixed
import TensorLabelWitness
import SingleDefect

/-! Minimum output entropy for the displayed label channel and its conjugate
product. The replaced label on a rejected input is part of this channel. -/
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix Finset
namespace QECC.LabelOutput
open QECC.Tensor QECVerification
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

theorem label_complete (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) (hk : 0 < Fintype.card I) :
    (Fintype.card I : ℝ)⁻¹ • ∑ s, (labelKraus U P s)ᴴ * labelKraus U P s = 1 := by
  let Q := 1-P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hqq : Q*Q = Q := by simp [Q, sub_mul, mul_sub, hpp]
  have hacc (i : I) : (U i * P)ᴴ * (U i * P) = P := by
    rw [Matrix.conjTranspose_mul, hP.eq, ← Matrix.mul_assoc _ (U i) P,
      Matrix.mul_assoc P, hU, Matrix.mul_one, hpp]
  have hs : (∑ b : N, (labelKraus U P (.inl b))ᴴ * labelKraus U P (.inl b)) =
      ∑ i, ((U i * P)ᴴ * (U i * P)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, labelKraus]
    rw [Finset.sum_comm]
    rfl
  have hrej (a : I) (b : N) : (Matrix.single a b (1:ℂ) * Q)ᴴ * (Matrix.single a b (1:ℂ) * Q) =
      Q * Matrix.single b b 1 * Q := by
    rw [Matrix.conjTranspose_mul, hQ.eq, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc _ (Matrix.single a b (1:ℂ)) Q, Matrix.mul_assoc Q,
      Matrix.single_mul_single_same, one_mul]
  have hkk : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Fintype.sum_sum_type, hs, Fintype.sum_prod_type]
  simp only [labelKraus, hacc, show 1-P=Q from rfl, hrej,
    ← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one, hqq,
    Finset.sum_const, Finset.card_univ, smul_add]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hkk, one_smul, Q, add_sub_cancel]

private theorem square_trace {J : Type*} [Fintype J] (K : J → Matrix I N ℂ) (w : ℝ)
    (h : w • ∑ j, (K j)ᴴ * K j = 1) (ρ : Matrix (N×N) (N×N) ℂ) :
    (w^2 • ∑ s, ∑ t, (((K t).map star) ⊗ₖ K s) * ρ * (((K t).map star) ⊗ₖ K s)ᴴ).trace =
      ρ.trace := by
  have hb : w • (∑ j, ((K j).map star)ᴴ * (K j).map star) = 1 := by
    ext a b
    have ht := congrArg (fun M : Matrix N N ℂ => star (M a b)) h
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.real_smul, star_mul, mul_comm, mul_left_comm, mul_assoc,
      Matrix.one_apply, apply_ite] using ht
  have hprod : w^2 • (∑ s, ∑ t, (((K t).map star) ⊗ₖ K s)ᴴ * (((K t).map star) ⊗ₖ K s)) = 1 := by
    have hh := congrArg₂ (fun X Y : Matrix N N ℂ => X ⊗ₖ Y) hb h
    rw [Matrix.one_kronecker_one] at hh
    rw [← hh]
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Complex.real_smul, Complex.ofReal_pow, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.sum_congr rfl; intro _ _
    ring
  have hh := congrArg (fun M : Matrix (N×N) (N×N) ℂ => (M*ρ).trace) hprod
  simp only [Matrix.one_mul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul] at hh
  simp only [Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle _ ρ _]
  exact hh

theorem label_tensor_state (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) (hk : 0 < Fintype.card I)
    (ρ : Matrix (N×N) (N×N) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    (labelTensor U P ρ).PosSemidef ∧ (labelTensor U P ρ).trace=1 := by
  constructor
  · unfold labelTensor
    apply Matrix.PosSemidef.smul _ (by positivity)
    exact Matrix.posSemidef_sum univ (fun s _ => Matrix.posSemidef_sum univ fun t _ =>
      hρ.mul_mul_conjTranspose_same _)
  · unfold labelTensor
    rw [← inv_pow]
    exact (square_trace _ _ (label_complete U hU P hP hpp hk) ρ).trans ht

variable {k n d : ℕ} [NeZero k] [NeZero n] [NeZero d]

private theorem restricted_isometry (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) (i : Fin k) : ((U i : Physical n)*J)ᴴ * ((U i : Physical n)*J) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
    ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]

theorem label_single_state (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) (ρ : Physical n) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    let B := labelChannel (fun i => (U i : Physical n)) (J*Jᴴ) ρ
    B.PosSemidef ∧ B.trace=1 := by
  have h := label_channel_one_use U J hJ
    (deviation_le_defect_sq _ (restricted_isometry U J hJ)) ρ hρ ht
  exact ⟨h.choose, h.choose_spec.1⟩

def labelMinimum (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) : ℝ :=
  sInf (Set.range fun a : {ρ : Physical n // ρ.PosSemidef ∧ ρ.trace=1} =>
    vonNeumannEntropy _ (label_single_state U J hJ a.val a.property.1 a.property.2).1.1)

def labelProductMinimum (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) (hk : 0 < Fintype.card I) : ℝ :=
  sInf (Set.range fun a : {ρ : Matrix (N×N) (N×N) ℂ // ρ.PosSemidef ∧ ρ.trace=1} =>
    vonNeumannEntropy _ (label_tensor_state U hU P hP hpp hk a.val a.property.1 a.property.2).1.1)

theorem label_minimum_bounds (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) :
    let C := knillLaflammeDefect (fun i => (U i : Physical n)*J)
    Real.log k - Real.log (1+C^2/k) ≤ labelMinimum U J hJ ∧
      ∀ c : ℝ, C ≤ c → c ≤ 1 → Real.log k - QECSpectrum.g (-c)/k ≤ labelMinimum U J hJ := by
  letI : Nonempty {ρ : Physical n // ρ.PosSemidef ∧ ρ.trace=1} := ⟨⟨uniformMat n,uniform_density⟩⟩
  have hf := label_channel_one_use U J hJ (deviation_le_defect_sq _ (restricted_isometry U J hJ))
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨a,rfl⟩
    exact (hf _ a.property.1 a.property.2).choose_spec.2.1
  · intro c hCc hc
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨a,rfl⟩
    exact (hf _ a.property.1 a.property.2).choose_spec.2.2 c (Real.sqrt_nonneg _) hCc hc

theorem label_product_minimum_bound (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) {d : ℝ}
    (hd : 0 < d) (ht : P.trace = (d : ℂ)) (hn : 0 < Fintype.card N)
    (hk : 2 ≤ Fintype.card I) (hr : 1/(Fintype.card I : ℝ) ≤ d/Fintype.card N) :
    let k : ℝ := Fintype.card I
    let r := d/Fintype.card N
    labelProductMinimum U hU P hP hpp (by omega) ≤ 2 * Real.log k -
      (r * Real.log (r/(1/k)) + (1-r) * Real.log ((1-r)/(1-1/k))) / k := by
  obtain ⟨hX,hbound⟩ := label_bell_upper U hU P hP hpp hd ht hn hk hr
  refine le_trans (csInf_le ?_ ?_) hbound
  · refine ⟨0, ?_⟩
    rintro _ ⟨a,rfl⟩
    have hout := label_tensor_state U hU P hP hpp (by omega) a.val a.property.1 a.property.2
    exact vonNeumannEntropy_nonneg_of_posSemidef_trace_one hout.1 hout.2
  · exact ⟨⟨bellDensity P d,bellDensity_isState P hP hpp hd ht⟩,rfl⟩

#print axioms label_minimum_bounds
#print axioms label_product_minimum_bound
end
end QECC.LabelOutput
