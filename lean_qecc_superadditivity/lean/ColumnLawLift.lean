module
public import ConstructionUnitaryOrbit
public import MeanLaw
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Matrix Set MeasureTheory QECC.Construction
open scoped Matrix

def zeroOrSucc (n : ℕ) : (Unit ⊕ Fin n) ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|j) <;> rfl
  right_inv := by intro i; exact Fin.cases rfl (fun _ ↦ rfl) i

abbrev U (I : Type*) [Fintype I] [DecidableEq I] := unitary (Matrix I I ℂ)

def permuteUnitary {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (a : U I) : U J := by
  let A : Matrix I I ℂ := a
  refine ⟨A.submatrix e.symm e.symm,?_⟩
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Aᴴ.submatrix e.symm e.symm) * (A.submatrix e.symm e.symm) = _
  rw [submatrix_mul_equiv, show Aᴴ*A=1 from Unitary.coe_star_mul_self a,submatrix_one_equiv]

def unitaryReindex {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) : U I ≃* U J where
  toFun := permuteUnitary e
  invFun := permuteUnitary e.symm
  left_inv a := by apply Subtype.ext; ext i j; simp [permuteUnitary]
  right_inv a := by apply Subtype.ext; ext i j; simp [permuteUnitary]
  map_mul' a b := by
    apply Subtype.ext
    exact (submatrix_mul_equiv (a : Matrix I I ℂ) (b : Matrix I I ℂ) e.symm e.symm e.symm).symm

/-- Right inclusion V ↦ 1 ⊕ V with the literal first coordinate zero. -/
def finComplement (n : ℕ) : U (Fin n) →* U (Fin (n+1)) :=
  (unitaryReindex (zeroOrSucc n)).toMonoidHom.comp complementInclusion

@[simp] theorem finComplement_zero_zero (n : ℕ) (V : U (Fin n)) :
    (finComplement n V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 0 = 1 := rfl

@[simp] theorem finComplement_zero_succ (n : ℕ) (V : U (Fin n)) (j : Fin n) :
    (finComplement n V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 j.succ = 0 := rfl

@[simp] theorem finComplement_succ_zero (n : ℕ) (V : U (Fin n)) (i : Fin n) :
    (finComplement n V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ 0 = 0 := rfl

@[simp] theorem finComplement_succ_succ (n : ℕ) (V : U (Fin n)) (i j : Fin n) :
    (finComplement n V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ j.succ =
      (V : Matrix (Fin n) (Fin n) ℂ) i j := rfl

theorem fin_fibres {n : ℕ} (a b : U (Fin (n+1)))
    (h : (a : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0 = (b : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0) :
    ∃ V : U (Fin n), b=a*finComplement n V := by
  let e := zeroOrSucc n
  let E := unitaryReindex e
  have hc : ((E.symm a : U (Unit ⊕ Fin n)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) *ᵥ
      (Pi.single (Sum.inl ()) 1 : Unit ⊕ Fin n → ℂ) =
      ((E.symm b : U (Unit ⊕ Fin n)) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ) *ᵥ
      (Pi.single (Sum.inl ()) (1:ℂ)) := by
    rw [mulVec_single_one,mulVec_single_one]
    funext i
    exact congrFun h (e i)
  obtain ⟨v,hv⟩ := equal_first_column_block_factor (E.symm a) (E.symm b) hc
  have H : E.symm b=E.symm a*complementInclusion v := Subtype.ext hv
  refine ⟨v,?_⟩
  change b = a * E (complementInclusion v)
  simpa only [map_mul,MulEquiv.apply_symm_apply] using congrArg E H

theorem continuous_finComplement (n : ℕ) : Continuous (finComplement n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous fun a : U (Fin n) ↦
    (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (a : Matrix _ _ ℂ))
      ((zeroOrSucc n).symm i) ((zeroOrSucc n).symm j)
  rcases (zeroOrSucc n).symm i with i|i <;> rcases (zeroOrSucc n).symm j with j|j
  all_goals first | exact continuous_const | exact continuous_subtype_val.matrix_elem _ _

open scoped QECMean
attribute [local instance] Construction.matrixMetrizable Construction.matrixSecondCountable
  Construction.unitaryMetrizable Construction.unitaryMetric

/-- The concrete recursive Haar step on Fin n, with marginal equality
in the ordinary complex coordinate space. -/
theorem fin_haar_extension {n : ℕ} (μ ν : Measure (U (Fin (n+1))))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsMulRightInvariant]
    (η : Measure (U (Fin n))) [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (hcol : ν.map (fun a : U (Fin (n+1)) ↦ (a : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0) =
            μ.map (fun a : U (Fin (n+1)) ↦ (a : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0)) :
    (ν.prod η).map (fun p ↦ p.1*finComplement n p.2)=μ := by
  let col (a : U (Fin (n+1))) := (a : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0
  have hc : Continuous col := continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i 0
  let R : U (Fin (n+1)) → Set.range col := fun a ↦ ⟨col a,a,rfl⟩
  have hr : Continuous R := hc.subtype_mk _
  have hs : MeasurableSet (Set.range col) := (isCompact_range hc).isClosed.measurableSet
  have hh : ν.map R = μ.map R := by
    apply (MeasurableEmbedding.subtype_coe hs).map_injective
    rw [Measure.map_map measurable_subtype_coe hr.measurable,Measure.map_map measurable_subtype_coe hr.measurable]
    exact hcol
  have hF : Continuous (fun p : U (Fin (n+1)) × U (Fin n) ↦ p.1*finComplement n p.2) :=
    continuous_fst.mul ((continuous_finComplement n).comp continuous_snd)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hF.aemeasurable f.continuous.aestronglyMeasurable]
  have hi : Integrable (fun p : U (Fin (n+1)) × U (Fin n) ↦ f (p.1*finComplement n p.2))
      (ν.prod η) := (f.continuous.comp hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  apply haar_stabilizer_extension μ ν η (finComplement n) (continuous_finComplement n) R hr _ _ hh f f.continuous
  · rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
  · intro a b h; exact fin_fibres a b (congrArg Subtype.val h)

end QECC.ColumnLaw
