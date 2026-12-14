import CapacityCertificate
import RealSquare

/-! The two-letter Pauli-extension rate for the real, code-tested
channel. The base map of the two-letter extension is the actual tensor
square of the Kraus map, expressed in paired qubit coordinates. -/
namespace QECShor.FlagTensor
open Matrix Finset QECPaper QECVerification QECC.Tensor QECPauli QECNumbers
open QECShor.MatrixExtension
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

def flat (b : ℕ) : (Fin (2^b) × Fin (2^b)) ≃ Fin (2^(b+b)) :=
  ((bitEquiv b).symm.prodCongr (bitEquiv b).symm).trans (pairedBasis b b)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def squareLinear {n : ℕ} (U : ι → Physical n) (P : Physical n) :
    PairMatrix (Fin n) →ₗ[ℂ] PairMatrix (Fin n) where
  toFun := square U P
  map_add' X Y := by
    simp only [square, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, square, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    apply sum_congr rfl; intro s _
    apply sum_congr rfl; intro t _
    exact smul_comm _ _ _

def baseSquare {b : ℕ} (U : ι → Physical (2^b)) (P : Physical (2^b)) :
    Mat (2^(b+b)) →ₗ[ℂ] Mat (2^(b+b)) :=
  let e := Matrix.reindexLinearEquiv ℂ ℂ (flat b) (flat b)
  e.toLinearMap.comp ((squareLinear U P).comp e.symm.toLinearMap)

private theorem trace_pull {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (X : Sq B) :
    (X.submatrix e e).trace = X.trace := Equiv.sum_comp e (fun i => X i i)

variable {b d : ℕ} [NeZero d] (U : ι → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ)
  (hJ : Jᴴ*J=1)
abbrev asMatrix (i : ι) : Physical (2^b) := U i

include hJ in
theorem singleBaseState (a : State (2^b)) :
    let X := krausMap (asMatrix U) (J*Jᴴ) a.val
    X.PosSemidef ∧ X.trace = 1 := by
  dsimp only
  rw [show krausMap (asMatrix U) (J*Jᴴ) a.val = projectedChannel U J a.val from
    weighted_channel_eq U J hJ a.val a.property.1]
  exact projectedChannel_density U J hJ _ a.property.1 a.property.2

theorem single_base_minimum :
    sInf (Set.range (S ∘ stateMap (krausMap (asMatrix U) (J*Jᴴ)) (singleBaseState U J hJ))) =
      projectedMinimum U J hJ := by
  unfold projectedMinimum
  apply congrArg sInf
  apply congrArg Set.range
  funext a
  exact vonNeumannEntropy_congr (weighted_channel_eq U J hJ a.val a.property.1) _ _

variable (ru : ∀ i, (asMatrix U i).map star = asMatrix U i)
  (rp : (J*Jᴴ).map star = J*Jᴴ)

include hJ ru rp in
private theorem square_state (X : PairMatrix (Fin (2^b))) (hp : X.PosSemidef) (ht : X.trace = 1) :
    (square (asMatrix U) (J*Jᴴ) X).PosSemidef ∧ (square (asMatrix U) (J*Jᴴ) X).trace = 1 := by
  obtain ⟨hP,hpp,_⟩ := projection_props J hJ
  have h := writtenOrder_density (asMatrix U) (fun i => Unitary.coe_star_mul_self (U i)) (J*Jᴴ)
    hP hpp (by simp) Fintype.card_pos X hp ht
  simpa only [writtenOrderChannel, real_testOperator _ _ ru rp, square] using h

include hJ ru rp in
theorem pairBaseState (a : State (2^(b+b))) :
    let X := baseSquare (asMatrix U) (J*Jᴴ) a.val
    X.PosSemidef ∧ X.trace = 1 := by
  obtain ⟨hp,ht⟩ := square_state U J hJ ru rp _ (a.property.1.submatrix (flat b))
    ((trace_pull (flat b) a.val).trans a.property.2)
  exact ⟨hp.submatrix (flat b).symm, (trace_pull _ _).trans ht⟩

theorem pair_base_minimum :
    sInf (Set.range (S ∘ stateMap (baseSquare (asMatrix U) (J*Jᴴ)) (pairBaseState U J hJ ru rp))) =
      squareMinimum (asMatrix U) (J*Jᴴ) := by
  apply congrArg sInf
  ext s
  constructor
  · rintro ⟨a,rfl⟩
    let X := a.val.submatrix (flat b) (flat b)
    have hp := a.property.1.submatrix (flat b)
    have ht := (trace_pull (flat b) a.val).trans a.property.2
    have hY := (square_state U J hJ ru rp X hp ht).1.isHermitian
    exact ⟨X,hp,ht,hY,(vonNeumannEntropy_submatrix_equiv (flat b).symm _ hY).symm⟩
  · rintro ⟨X,hp,ht,hY,rfl⟩
    let a : State (2^(b+b)) := ⟨X.submatrix (flat b).symm (flat b).symm,
      hp.submatrix _, (trace_pull _ X).trans ht⟩
    refine ⟨a, ?_⟩
    have hback : a.val.submatrix (flat b) (flat b) = X := by ext i j; simp [a]
    have he : baseSquare (asMatrix U) (J*Jᴴ) a.val =
        (square (asMatrix U) (J*Jᴴ) X).submatrix (flat b).symm (flat b).symm := by
      change (square _ _ (a.val.submatrix (flat b) (flat b))).submatrix _ _ = _
      rw [hback]
    exact (vonNeumannEntropy_congr he _ _).trans (vonNeumannEntropy_submatrix_equiv _ _ hY)

theorem physical_two_letter_rate (a : State (2^b)) (a₂ : State (2^(b+b)))
    (gap : gapBound ≤ 2 * projectedMinimum U J hJ - squareMinimum (asMatrix U) (J*Jᴴ)) :
    chi S (@mixState (2^b))
      (physical (krausMap (asMatrix U) (J*Jᴴ)) (W b) (singleBaseState U J hJ) a) + 2/10^8 <
    chi S (@mixState (2^(b+b)))
      (physical (baseSquare (asMatrix U) (J*Jᴴ)) (pairedRotation b b)
        (pairBaseState U J hJ ru rp) a₂) / 2 := by
  apply two_letter_advantage
  rwa [single_base_minimum U J hJ, pair_base_minimum U J hJ ru rp]

#print axioms physical_two_letter_rate

theorem physical_rate_of_defect {b d : ℕ} [NeZero d]
    (U : Fin (2^17) → unitary (Physical (2^b))) (J : Matrix (Fin (2^b)) (Fin d) ℂ) (hJ : Jᴴ*J=1)
    (ru : ∀ i, (asMatrix U i).map star = asMatrix U i) (rp : (J*Jᴴ).map star = J*Jᴴ)
    (hn : 2^b = 2^50) (hd : d = 2^45) (bound : codeDefect U J ≤ 0.433)
    (a : State (2^b)) (a₂ : State (2^(b+b))) :
    chi S (@mixState (2^b))
      (physical (krausMap (asMatrix U) (J*Jᴴ)) (W b) (singleBaseState U J hJ) a) + 2/10^8 <
    chi S (@mixState (2^(b+b)))
      (physical (baseSquare (asMatrix U) (J*Jᴴ)) (pairedRotation b b)
        (pairBaseState U J hJ ru rp) a₂) / 2 :=
  physical_two_letter_rate U J hJ ru rp a a₂ (fifty_qubit_real_square U J hJ hn hd ru rp bound).1

#print axioms physical_rate_of_defect
end
end QECShor.FlagTensor
