import PhysicalKraus

/-! The tensor product of each normalized Kraus family is the precise
two-use base map in the finite entropy and Pauli-extension theorems. -/
namespace QECShor.FlagTensor
open Matrix Finset QECPaper QECVerification QECC.Tensor QECC.LabelOutput QECPauli
open scoped Matrix ComplexOrder Kronecker
noncomputable section

theorem absorb_tensor {K I O : Type} [Fintype K] [Fintype I] [Fintype O]
    (w : K → ℝ) (V : K → Matrix O I ℂ) (hn : ∀k,0 ≤ w k) (s t : K) (X : Sq (I×I)) :
    (absorb w V s ⊗ₖ absorb w V t)*X*(absorb w V s ⊗ₖ absorb w V t)ᴴ =
      (w s*w t) • ((V s ⊗ₖ V t)*X*(V s ⊗ₖ V t)ᴴ) := by
  have he : (Real.sqrt (w t)*Real.sqrt (w s))*(Real.sqrt (w t)*Real.sqrt (w s)) = w s*w t := by
    rw [mul_mul_mul_comm, ← sq, ← sq, Real.sq_sqrt (hn t),Real.sq_sqrt (hn s),mul_comm]
  simp only [absorb,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.conjTranspose_smul,
    star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

variable {b t d k : ℕ} [NeZero k] [NeZero d]

theorem data_pair_action (U : Fin k → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ)
    (X : Sq (Fin (2^b)×Fin (2^b))) :
    ∑ s,∑ t, (dataFamily U J s ⊗ₖ dataFamily U J t)*X*(dataFamily U J s ⊗ₖ dataFamily U J t)ᴴ =
      (baseSquare (asMatrix U) (J*Jᴴ) (X.submatrix (flat b).symm (flat b).symm)).submatrix (flat b) (flat b) := by
  have he : (baseSquare (asMatrix U) (J*Jᴴ) (X.submatrix (flat b).symm (flat b).symm)).submatrix (flat b) (flat b) =
      square (asMatrix U) (J*Jᴴ) X := by
    change ((square _ _ ((X.submatrix _ _).submatrix (flat b) (flat b))).submatrix (flat b).symm (flat b).symm).submatrix (flat b) (flat b) = _
    simp
  rw [he]
  have hn (j : TestIndex (Fin k) (Fin (2^b))) : 0≤testWeight j := by cases j <;> simp [testWeight]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => absorb_tensor _ _ hn s t X

theorem label_pair_action (U : Fin (2^t) → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ)
    (ru : ∀ i,(asMatrix U i).map star=asMatrix U i) (rp : (J*Jᴴ).map star=J*Jᴴ)
    (X : Sq (Fin (2^b)×Fin (2^b))) :
    ∑ s,∑ k, (labelFamily U J s ⊗ₖ labelFamily U J k)*X*(labelFamily U J s ⊗ₖ labelFamily U J k)ᴴ =
      (flattenedPair (asMatrix U) (J*Jᴴ) (X.submatrix (flat b).symm (flat b).symm)).submatrix (flat t) (flat t) := by
  have he : (flattenedPair (asMatrix U) (J*Jᴴ) (X.submatrix (flat b).symm (flat b).symm)).submatrix (flat t) (flat t) =
      labelTensor (asMatrix U) (J*Jᴴ) X := by
    change ((labelTensor _ _ ((X.submatrix _ _).submatrix (flat b) (flat b))).submatrix (flat t).symm (flat t).symm).submatrix (flat t) (flat t) = _
    simp
  rw [he,label_ordinary_square _ _ ru rp,Fintype.card_fin,Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  have hw : (((2^t:ℕ):ℝ)^2)⁻¹ = ((2^t:ℕ):ℝ)⁻¹ * ((2^t:ℕ):ℝ)⁻¹ := by rw [← inv_pow,pow_two]
  simp only [hw]
  exact sum_congr rfl fun s _ => sum_congr rfl fun k _ =>
    absorb_tensor (fun _ => ((2^t:ℕ):ℝ)⁻¹) (labelKraus (asMatrix U) (J*Jᴴ)) (fun _ => by positivity) s k X

#print axioms data_pair_action
#print axioms label_pair_action
end
end QECShor.FlagTensor
