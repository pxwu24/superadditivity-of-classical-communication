import LabelGap

/-! The 84-to-17 variant: one and two independent Pauli flags applied to
the physical label-output Kraus maps. The input basis on an entangled pair
is reindexed explicitly before its entropy is optimized. -/
namespace QECC.LabelOutput
open Matrix Finset QECPaper QECVerification QECNumbers QECPauli
open QECShor QECShor.MatrixExtension QECShor.FlagTensor
open scoped Matrix ComplexOrder
noncomputable section

def labelLinear {k n : ℕ} (U : Fin k → Physical n) (P : Physical n)
    (hP : P.IsHermitian) (hpp : P*P=P) : Mat n →ₗ[ℂ] Mat k where
  toFun := labelChannel U P
  map_add' X Y := by simp [labelChannel_kraus U P _ hP hpp, Matrix.mul_add,Matrix.add_mul,sum_add_distrib,smul_add]
  map_smul' c X := by
    simp only [labelChannel_kraus U P _ hP hpp,Matrix.mul_smul,Matrix.smul_mul, ← smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

def labelPairLinear {k n : ℕ} (U : Fin k → Physical n) (P : Physical n) :
    Sq (Fin n×Fin n) →ₗ[ℂ] Sq (Fin k×Fin k) where
  toFun := labelTensor U P
  map_add' X Y := by simp [labelTensor,Matrix.mul_add,Matrix.add_mul,sum_add_distrib,smul_add]
  map_smul' c X := by
    simp only [labelTensor,Matrix.mul_smul,Matrix.smul_mul, ← smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

def flattenedPair {b t : ℕ} (U : Fin (2^t) → Physical (2^b)) (P : Physical (2^b)) :
    Mat (2^(b+b)) →ₗ[ℂ] Mat (2^(t+t)) :=
  (Matrix.reindexLinearEquiv ℂ ℂ (flat t) (flat t)).toLinearMap.comp
    ((labelPairLinear U P).comp (Matrix.reindexLinearEquiv ℂ ℂ (flat b) (flat b)).symm.toLinearMap)

private theorem tp {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (x : Sq B) :
    (x.submatrix e e).trace = x.trace := Equiv.sum_comp e (fun i => x i i)

variable {b t d : ℕ} [NeZero d] (U : Fin (2^t) → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ)
  (hJ : Jᴴ*J=1)

theorem single_label_out (x : State (2^b)) :
    let Y := labelLinear (asMatrix U) (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1 x.val
    Y.PosSemidef ∧ Y.trace=1 := label_single_state U J hJ x.val x.property.1 x.property.2

theorem single_label_minimum :
    sInf (Set.range (S ∘ stateMap
      (labelLinear (asMatrix U) (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1)
      (single_label_out U J hJ))) = labelMinimum U J hJ := rfl

include hJ in
theorem pair_label_out (a : State (2^(b+b))) :
    let Y := flattenedPair (asMatrix U) (J*Jᴴ) a.val
    Y.PosSemidef ∧ Y.trace=1 := by
  have h := label_tensor_state (asMatrix U) (fun i => Unitary.coe_star_mul_self (U i)) (J*Jᴴ)
    (projection_props J hJ).1 (projection_props J hJ).2.1 (by simp)
    (a.val.submatrix (flat b) (flat b)) (a.property.1.submatrix _) ((tp _ _).trans a.property.2)
  exact ⟨h.1.submatrix (flat t).symm,(tp (flat t).symm _).trans h.2⟩

theorem reindexed_label_minimum :
    sInf (Set.range (S ∘ stateMap (flattenedPair (asMatrix U) (J*Jᴴ)) (pair_label_out U J hJ))) =
      labelProductMinimum (asMatrix U) (fun i => Unitary.coe_star_mul_self (U i)) (J*Jᴴ)
        (projection_props J hJ).1 (projection_props J hJ).2.1 (by simp) := by
  apply congrArg sInf
  ext s
  constructor
  · rintro ⟨a,rfl⟩
    let x := a.val.submatrix (flat b) (flat b)
    have hp := a.property.1.submatrix (flat b)
    have ht := (tp (flat b) a.val).trans a.property.2
    exact ⟨⟨x,hp,ht⟩,(vonNeumannEntropy_submatrix_equiv (flat t).symm _ _).symm⟩
  · rintro ⟨⟨x,hp,ht⟩,rfl⟩
    let a : State (2^(b+b)) := ⟨x.submatrix (flat b).symm (flat b).symm,hp.submatrix _,(tp _ _).trans ht⟩
    refine ⟨a,?_⟩
    have hh : a.val.submatrix (flat b) (flat b) = x := by ext i j; simp [a]
    have he : flattenedPair (asMatrix U) (J*Jᴴ) a.val =
        (labelTensor (asMatrix U) (J*Jᴴ) x).submatrix (flat t).symm (flat t).symm := by
      change (labelTensor _ _ (a.val.submatrix (flat b) (flat b))).submatrix _ _ = _
      rw [hh]
    exact (vonNeumannEntropy_congr he _ _).trans (vonNeumannEntropy_submatrix_equiv _ _ _)

theorem label_two_letter_rate {b d : ℕ} [NeZero d]
    (U : Fin (2^17) → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ) (hJ : Jᴴ*J=1)
    (hn : 2^b = 2^50) (hd : d=2^45) (bound : codeDefect U J ≤ 0.433)
    (a : State (2^b)) (a₂ : State (2^(b+b))) :
    chi S (@mixState (2^17)) (physical
      (labelLinear (asMatrix U) (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1)
      (W 17) (single_label_out U J hJ) a) + 2/10^8 <
      chi S (@mixState (2^(17+17))) (physical (flattenedPair (asMatrix U) (J*Jᴴ))
        (pairedRotation 17 17) (pair_label_out U J hJ) a₂) / 2 := by
  apply two_letter_advantage 17 a a₂ _ _ (single_label_out U J hJ) (pair_label_out U J hJ)
  rw [single_label_minimum U J hJ,reindexed_label_minimum U J hJ]
  exact fifty_qubit_label_gap U J hJ hn hd bound

#print axioms label_two_letter_rate
end
end QECC.LabelOutput
