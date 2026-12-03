import BlockRates
import PhysicalHolevo

/-! Equivalences between the flagged inputs for one or two uses and the
corresponding Shor-extension block indices. -/
namespace QECShor.FlagTensor
open Matrix Finset QECShor.MatrixExtension QECShor.BlockEnsembles QECPauli
open scoped Matrix ComplexOrder Kronecker
noncomputable section

abbrev Key (b : ℕ) := Bits b × Bits b
def oneFlagBasis (Z : Type) (d : ℕ) : (Z × Fin d) ≃ (Σ _ : Z,Fin d) where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.1,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def twoFlagBasis (Z : Type) (t : ℕ) :
    ((Z × Fin (2^t)) × (Z × Fin (2^t))) ≃ (Σ _ : Z×Z,Fin (2^(t+t))) where
  toFun x := ⟨(x.1.1,x.2.1), flat t (x.1.2,x.2.2)⟩
  invFun y := ((y.1.1,((flat t).symm y.2).1),(y.1.2,((flat t).symm y.2).2))
  left_inv := by rintro ⟨⟨z,x⟩,⟨w,y⟩⟩; simp
  right_inv := by rintro ⟨⟨z,w⟩,x⟩; simp

theorem paired_rotation_on_fin (b : ℕ) (z w : Key b) :
    ((pairedRotation b b (z,w) : Mat (2^(b+b))).submatrix (flat b) (flat b)) =
       ((W b z).val ⊗ₖ (W b w).val) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pairedRotation,flat,W,pairedMatrix,Matrix.kroneckerMap_apply,Matrix.submatrix_apply]

end
end QECShor.FlagTensor