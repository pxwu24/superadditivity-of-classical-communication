import FlagBases
namespace QECShor.FlagTensor
open Matrix Finset QECShor.MatrixExtension QECShor.BlockEnsembles QECPauli
open scoped Matrix ComplexOrder Kronecker
noncomputable section

private theorem sumFlags {Z K M : Type} [Fintype Z] [Fintype K] [AddCommMonoid M]
    (f : Z → Z → K → K → M) :
    (∑ u : Z×K,∑ v : Z×K,f u.1 v.1 u.2 v.2) = ∑ z,∑ w,∑ s,∑ k,f z w s k := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem flagged_square_matrix {t b : ℕ} {K : Type} [Fintype K]
    (V : K → Matrix (Fin (2^b)) (Fin (2^t)) ℂ)
    (G : Mat (2^(t+t)) →ₗ[ℂ] Mat (2^(b+b))) (hG : ∀ a : State (2^(t+t)), (G a.val).PosSemidef ∧ (G a.val).trace=1)
    (hGV : ∀ X : Sq (Fin (2^t)×Fin (2^t)), ∑ s,∑ k, (V s ⊗ₖ V k)*X*(V s ⊗ₖ V k)ᴴ =
        (G (X.submatrix (flat t).symm (flat t).symm)).submatrix (flat b) (flat b))
    (fallback : State (2^(t+t))) (x : Density ((Key b × Fin (2^t)) × (Key b × Fin (2^t)))) :
    let f := dressed (fun z ↦ (W b z).val) V
    (∑ u : Key b × K, ∑ v : Key b × K,
      (f u.1 u.2 ⊗ₖ f v.1 v.2) * x.val * (f u.1 u.2 ⊗ₖ f v.1 v.2)ᴴ) =
      (pull (flat b) (physical G (pairedRotation b b) hG fallback (pull (twoFlagBasis (Key b) t).symm x))).val := by
  dsimp only
  rw [sumFlags (fun z w s k ↦ (dressed (fun j ↦ (W b j).val) V z s ⊗ₖ dressed (fun j ↦ (W b j).val) V w k)
    * x.val * (dressed (fun j ↦ (W b j).val) V z s ⊗ₖ dressed (fun j ↦ (W b j).val) V w k)ᴴ), product_flag_formula]
  simp_rw [readFlag_pair,hGV]
  have sumZ (f : Key b × Key b → Mat (2^(b+b))) :
      (∑ z,f z).submatrix (flat b) (flat b) = ∑ z,∑ w, (f (z,w)).submatrix (flat b) (flat b) := by
    rw [Fintype.sum_prod_type]
    ext i j
    simp only [Matrix.sum_apply,Matrix.submatrix_apply]
  change _ = (raw G (pairedRotation b b) (pull (twoFlagBasis (Key b) t).symm x)).submatrix (flat b) (flat b)
  unfold raw
  rw [sumZ]
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro w _
  have hb : block (pull (twoFlagBasis (Key b) t).symm x) (z,w) =
      (x.val.submatrix (fun p : Fin (2^t)×Fin (2^t) => ((z,p.1),(w,p.2)))
        (fun p => ((z,p.1),(w,p.2)))).submatrix (flat t).symm (flat t).symm := rfl
  rw [hb]
  have hh (Y : Mat (2^(b+b))) :
      (((pairedRotation b b (z,w)).val * Y * (pairedRotation b b (z,w)).valᴴ).submatrix (flat b) (flat b)) =
      ((W b z).val ⊗ₖ (W b w).val) * Y.submatrix (flat b) (flat b) * ((W b z).val ⊗ₖ (W b w).val)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (flat b) _,← Matrix.submatrix_mul_equiv _ _ _ (flat b) _,
      ← Matrix.conjTranspose_submatrix,paired_rotation_on_fin]
  exact (hh _).symm

#print axioms flagged_square_matrix
end
end QECShor.FlagTensor