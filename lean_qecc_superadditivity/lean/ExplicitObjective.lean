import AlgebraicCoordinates
import SpherePolynomial

/-! An explicit finite expression for the actual detector objective. The
polynomial is built directly from its two sets of real sphere coordinates. -/
namespace QECC.Algebraic
open Matrix Finset QECDetector QECSphereMoments Metric MeasureTheory MvPolynomial
open scoped Matrix InnerProductSpace
noncomputable section
variable {K D A : Type*} [LinearOrder K] [Fintype K] [Fintype D] [DecidableEq D] [Fintype A]

abbrev AuxPoly (K D : Type*) [LT K] := MvPolynomial (Variables K D) ℂ

def complexPair {S : Type*} (a b : S) (conj : Bool) : MvPolynomial S ℂ :=
  X a + X b * C (if conj then -Complex.I else Complex.I)

def vectorEntry (i : D) (conj : Bool) : AuxPoly K D :=
  complexPair (.inr ⟨i,0⟩) (.inr ⟨i,1⟩) conj

def upperEntry (p : Upper K) (conj : Bool) : AuxPoly K D :=
  complexPair (.inl ⟨p,0⟩) (.inl ⟨p,1⟩) conj * C ((Real.sqrt 2 : ℂ)⁻¹)

def weightEntry (i j : K) : AuxPoly K D :=
  if h : i < j then upperEntry ⟨(i,j),h⟩ false
  else if g : j < i then upperEntry ⟨(j,i),g⟩ true else 0

private theorem pair_value (z : ℂ) (b : Bool) :
    (z.re:ℂ) + (z.im:ℂ)*(if b then -Complex.I else Complex.I) = if b then star z else z := by
  cases b
  · exact Complex.re_add_im z
  · apply Complex.ext <;> simp

theorem eval_vectorEntry (s : Domain K D) (i : D) (b : Bool) :
    eval (coords s) (vectorEntry i b) = if b then star (s.2.val i) else s.2.val i := by
  simp only [vectorEntry,complexPair,map_add,map_mul,eval_X,eval_C]
  change ((realImagBasis D).repr s.2.val ⟨i,0⟩:ℂ) +
    ((realImagBasis D).repr s.2.val ⟨i,1⟩:ℂ)*_ = _
  rw [realImag_zero,realImag_one,pair_value]

theorem eval_upperEntry (s : Domain K D) (p : Upper K) (b : Bool) :
    eval (coords s) (upperEntry p b) = if b then star (s.1.val.val p.val) else s.1.val.val p.val := by
  let t : ℂ := (Real.sqrt 2:ℝ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  simp only [upperEntry,complexPair,map_add,map_mul,eval_X,eval_C]
  change (((weightBasis K).repr s.1.val ⟨p,0⟩:ℂ) +
    ((weightBasis K).repr s.1.val ⟨p,1⟩:ℂ)*_) * t⁻¹ = _
  rw [weight_real,weight_imag,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [mul_assoc (Real.sqrt 2 : ℂ) ((s.1.val.val p.val).im : ℂ),← mul_add,pair_value]
  change (t * _) * t⁻¹ = _
  field_simp

theorem eval_weightEntry (s : Domain K D) (i j : K) :
    eval (coords s) (weightEntry i j) = matrixOf s.1.val i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [weightEntry,h,eval_upperEntry,matrixOf]
  · subst j; simp [weightEntry,matrixOf,s.1.val.property.2]
  · simp [weightEntry,h,not_lt.mpr h.le,eval_upperEntry,matrixOf,s.1.val.property.1]

variable (Q : A → K → unitary (Matrix D D ℂ))

def rayleighPoly : AuxPoly K D :=
  ∑ u, vectorEntry u true * ∑ v,
    (∑ i, ∑ j, weightEntry i j * C (QECReal.relativeAverage Q i j u v)) * vectorEntry v false

theorem eval_rayleighPoly (s : Domain K D) :
    eval (coords s) (rayleighPoly Q) = (rayleigh (testMatrix Q s.1.val) s.2.val : ℂ) := by
  have hv : eval (coords s) (rayleighPoly Q) =
      star (WithLp.ofLp s.2.val) ⬝ᵥ (testMatrix Q s.1.val *ᵥ WithLp.ofLp s.2.val) := by
    simp [rayleighPoly,eval_vectorEntry,eval_weightEntry,testMatrix,QECReal.weighted,
      dotProduct,Matrix.mulVec,Matrix.sum_apply]
  rw [hv]
  let z := star (WithLp.ofLp s.2.val) ⬝ᵥ (testMatrix Q s.1.val *ᵥ WithLp.ofLp s.2.val)
  have hz : star z=z := (testMatrix_hermitian Q s.1.val).star_dotProduct_mulVec_comm _ _
  have hy : z.im=0 := by have h := congrArg Complex.im hz; change -z.im=z.im at h; linarith
  have hx : rayleigh (testMatrix Q s.1.val) s.2.val=z.re := by
    rw [rayleigh,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]; rfl
  rw [hx]
  exact Complex.ext rfl (by simpa using hy)

def angularPoly : AuxPoly K D :=
  let m := Fintype.card D
  ∑ j ∈ range (16*m+1), (C (theta m : ℂ)*rayleighPoly Q)^(2*j) *
      C (((2*j).factorial:ℂ)⁻¹)

theorem eval_angularPoly (s : Domain K D) :
    eval (coords s) (angularPoly Q) =
      (testPoly (Fintype.card D) (rayleigh (testMatrix Q s.1.val) s.2.val):ℂ) := by
  simp [angularPoly,eval_rayleighPoly,testPoly,QECBudget.evenSum,div_eq_mul_inv]

def angularSum : ℂ :=
  let p := angularPoly Q
  ∑ d ∈ p.support, p.coeff d *
    ((momentQ (Fintype.card K*(Fintype.card K-1)) (fun i ↦ d (Sum.inl i)):ℂ) *
     (momentQ (2*Fintype.card D) (fun j ↦ d (Sum.inr j)):ℂ))

variable [Nonempty D] [Nontrivial (WeightSpace K)]

theorem angularSum_eq : angularSum Q = (angularMoment Q:ℂ) := by
  have hh := integral_eval_exact (weightBasis K) (realImagBasis D) (angularPoly Q)
  rw [weights_real_dimension,vector_real_dimension] at hh
  change (∫ s : Domain K D, eval (coords s) (angularPoly Q)
    ∂(sphereLaw (WeightSpace K)).prod (sphereLaw (EuclideanSpace ℂ D))) = angularSum Q at hh
  rw [← hh]
  simp_rw [eval_angularPoly]
  have co : Continuous (fun s : Domain K D =>
      (testPoly (Fintype.card D) (rayleigh (testMatrix Q s.1.val) s.2.val):ℂ)) := by
    change Continuous (fun s : Domain K D =>
      ((testPoly (Fintype.card D) (rayleigh (testMap Q s.1.val) s.2.val) : ℝ):ℂ))
    unfold testPoly QECBudget.evenSum rayleigh; fun_prop
  rw [integral_prod _ (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_complex_ofReal,angularMoment]

/-- Evaluates (16) with a finite polynomial coefficient sum and rational
sphere moments in the actual dimensions. -/
theorem objective_explicit :
    objective Q =
      1000 * (3:ℝ)^(Fintype.card D-1) * 1001^(Fintype.card K^2) /
        testPoly (Fintype.card D) 0.287 * (angularSum Q).re +
      10^6/(Fintype.card D:ℝ)^2 * traceEnergy Q := by
  rw [angularSum_eq]; rfl

#print axioms objective_explicit
end
end QECC.Algebraic
