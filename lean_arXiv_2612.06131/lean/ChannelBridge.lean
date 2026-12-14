import SingleDefect
import TensorChannel

namespace QECPaper
open QECVerification QECC.Tensor Matrix Finset
open scoped Matrix ComplexOrder
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n d : ℕ}

/-- The complex-linear, single-use channel whose Kraus products appear in
the two-use bound. The reject term is complex linear on all matrices. -/
def krausMap (U : I → Physical n) (P : Physical n) : Physical n →ₗ[ℂ] Physical n where
  toFun X := ∑ s : TestIndex I (Fin n), testWeight s •
    (testOperator U P s * X * (testOperator U P s)ᴴ)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem replacement (X : Physical n) :
    (∑ a : Fin n, ∑ b : Fin n, Matrix.single a b 1 * X * Matrix.single b a 1) =
      X.trace • 1 := by
  simp_rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, Matrix.diag]
  · have hno (a : Fin n) : ¬ (a=i ∧ a=j) := fun h => hij (h.1.symm.trans h.2)
    simp [Matrix.sum_apply, hij, hno]

theorem projection_props (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ * J = 1) :
    (J*Jᴴ).IsHermitian ∧ (J*Jᴴ)*(J*Jᴴ)=J*Jᴴ ∧ (J*Jᴴ).trace = (d : ℂ) := by
  refine ⟨(Matrix.posSemidef_self_mul_conjTranspose J).isHermitian, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, hJ]
    simp

omit [DecidableEq I] in
theorem weighted_channel_eq (U : I → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (ρ : Physical n) (hρ : ρ.PosSemidef) :
    krausMap (fun i => (U i : Physical n)) (J*Jᴴ) ρ = projectedChannel U J ρ := by
  let P := J*Jᴴ
  let Q := 1-P
  obtain ⟨hP, hpp, _⟩ := projection_props J hJ
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hqq : Q*Q = Q := by
    change (1-J*Jᴴ)*(1-J*Jᴴ) = 1-J*Jᴴ
    simp [sub_mul, mul_sub, hpp]
  have htr : (Q*ρ*Q).trace = (Q*ρ).trace := by
    rw [Matrix.trace_mul_cycle, hqq]
  have hreal : (((Q*ρ).trace.re : ℝ) : ℂ) = (Q*ρ).trace := by
    have hx := hρ.mul_mul_conjTranspose_same Q
    rw [hQ.eq] at hx
    have h := (Complex.nonneg_iff.mp hx.trace_nonneg).2
    rw [htr] at h
    exact Complex.ext rfl (by simpa using h)
  have hacc (i : I) :
      ((U i : Physical n)*P) * ρ * ((U i : Physical n)*P)ᴴ =
        (U i : Physical n)*(P*ρ*P)*(U i : Physical n)ᴴ := by
    have hp' : Pᴴ=P := hP.eq
    simp [Matrix.conjTranspose_mul, hp', Matrix.mul_assoc]
  have hrej (a b : Fin n) :
      (Matrix.single a b 1*Q)*ρ*(Matrix.single a b 1*Q)ᴴ =
      Matrix.single a b 1*(Q*ρ*Q)*Matrix.single b a 1 := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, hQ.eq, Matrix.mul_assoc]
  change (∑ s : TestIndex I (Fin n), testWeight s •
    (testOperator (fun i => (U i : Physical n)) P s * ρ *
     (testOperator (fun i => (U i : Physical n)) P s)ᴴ)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [testWeight, testOperator, show 1-P = Q by rfl, hacc, hrej,
    ← Finset.smul_sum, replacement, htr, Fintype.card_fin]
  unfold projectedChannel
  change _ + _ = _ + ((Q*ρ).trace.re) • uniformMat n
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp [uniformMat, Complex.real_smul, hreal, mul_comm]
  · simp [uniformMat, hij]

#print axioms weighted_channel_eq
end
end QECPaper
