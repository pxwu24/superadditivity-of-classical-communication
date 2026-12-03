import DetectorSpace
import Mathlib.Tactic

noncomputable section
namespace QECSphereMoments
open QECDetector Finset WithLp

def realImagBasis (I : Type*) [Fintype I] :
    OrthonormalBasis ((i : I) × Fin 2) ℝ (EuclideanSpace ℂ I) :=
  Pi.orthonormalBasis (fun _ : I ↦ Complex.orthonormalBasisOneI)

theorem realImag_zero {I : Type*} [Fintype I] (x : EuclideanSpace ℂ I) (i : I) :
    (realImagBasis I).repr x ⟨i,0⟩ = (x i).re := by
  change Complex.orthonormalBasisOneI.repr (x i) 0 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]; rfl

theorem realImag_one {I : Type*} [Fintype I] (x : EuclideanSpace ℂ I) (i : I) :
    (realImagBasis I).repr x ⟨i,1⟩ = (x i).im := by
  change Complex.orthonormalBasisOneI.repr (x i) 1 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]; rfl

variable {K : Type*} [LinearOrder K] [Fintype K]
abbrev Upper (K : Type*) [LT K] := {p : K × K // p.1<p.2}

private theorem weight_upper_sum (w : WeightSpace K) :
    (∑ p : K×K, ‖w.val p‖^2) = 2 * ∑ p : Upper K, ‖w.val p.val‖^2 := by
  let F (p : K×K) := ‖w.val p‖^2
  let f (p : K×K) := if p.1<p.2 then F p else 0
  have symm (i j : K) : F (i,j) = F (j,i) := by
    unfold F
    rw [← w.property.1 i j]
    simp
  have split (p : K × K) : F p = f p + f p.swap := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,not_lt.mpr h.le]
    · subst j; simp [F,f,w.property.2]
    · simp [f,h,not_lt.mpr h.le,symm i j]
  have sub : (∑ p, f p) = ∑ p : Upper K, F p.val := by
    rw [show (∑ p, f p) = ∑ p ∈ univ.filter (fun p : K×K ↦ p.1<p.2), F p by simp [f,Finset.sum_filter]]
    exact Finset.sum_subtype _ (by simp) _
  have sw : (∑ p : K×K, f p.swap) = ∑ p, f p := (Equiv.prodComm K K).sum_comp f
  calc (∑ p, F p) = ∑ p, (f p + f p.swap) := sum_congr rfl (fun p _ ↦ split p)
       _ = _ := by rw [sum_add_distrib,sw,sub]; ring

def upperMap (w : WeightSpace K) : EuclideanSpace ℂ (Upper K) :=
  toLp 2 fun p ↦ (Real.sqrt 2:ℂ)*w.val p.val

def weightUpperIsometry : WeightSpace K →ₗᵢ[ℝ] EuclideanSpace ℂ (Upper K) where
  toFun := upperMap
  map_add' a b := by
    ext p
    change (Real.sqrt 2:ℂ) * (a.val p.val + b.val p.val) =
      (Real.sqrt 2:ℂ)*a.val p.val + (Real.sqrt 2:ℂ)*b.val p.val
    ring
  map_smul' r a := by
    ext p
    change (Real.sqrt 2:ℂ)*(r • a.val p.val) = r • ((Real.sqrt 2:ℂ)*a.val p.val)
    simp [Complex.real_smul,mul_left_comm]
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖upperMap w‖^2 = ‖w.val‖^2
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,weight_upper_sum]
    simp [upperMap,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Finset.mul_sum]

def fillUpper (v : EuclideanSpace ℂ (Upper K)) (i j : K) : ℂ :=
  if h : i < j then v ⟨(i,j),h⟩/(Real.sqrt 2:ℂ)
  else if g : j < i then star (v ⟨(j,i),g⟩/(Real.sqrt 2:ℂ)) else 0

def weightUpperEquiv : WeightSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Upper K) := by
  apply LinearIsometryEquiv.ofSurjective (weightUpperIsometry (K := K))
  intro v
  let w : WeightSpace K := ⟨toLp 2 (fun p : K×K ↦ fillUpper v p.1 p.2),by
    constructor
    · intro i j
      change star (fillUpper v j i) = fillUpper v i j
      rcases lt_trichotomy i j with h|h|h
      · simp [fillUpper,h,not_lt.mpr h.le]
      · subst j; simp [fillUpper]
      · simp [fillUpper,h,not_lt.mpr h.le]
    · intro i; simp [fillUpper]⟩
  refine ⟨w,?_⟩
  ext p
  change (Real.sqrt 2:ℂ)*fillUpper v p.val.1 p.val.2 = v p
  rw [fillUpper,dif_pos p.property]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))]

/-- The orthonormal upper-triangular coordinates are exactly sqrt(2)
times the real and imaginary parts of each upper off-diagonal entry. -/
def weightBasis (K : Type*) [LinearOrder K] [Fintype K] :
    OrthonormalBasis ((p : Upper K) × Fin 2) ℝ (WeightSpace K) :=
  (realImagBasis (Upper K)).map weightUpperEquiv.symm

theorem weight_real (w : WeightSpace K) (p : Upper K) :
    (weightBasis K).repr w ⟨p,0⟩ = Real.sqrt 2 * (w.val p.val).re := by
  change (realImagBasis (Upper K)).repr (weightUpperEquiv w) ⟨p,0⟩ = _
  rw [realImag_zero]
  change (((Real.sqrt 2:ℝ):ℂ)*w.val p.val).re = _
  simp

theorem weight_imag (w : WeightSpace K) (p : Upper K) :
    (weightBasis K).repr w ⟨p,1⟩ = Real.sqrt 2 * (w.val p.val).im := by
  change (realImagBasis (Upper K)).repr (weightUpperEquiv w) ⟨p,1⟩ = _
  rw [realImag_one]
  change (((Real.sqrt 2:ℝ):ℂ)*w.val p.val).im = _
  simp

theorem vector_real_dimension (I : Type*) [Fintype I] :
    Module.finrank ℝ (EuclideanSpace ℂ I) = 2 * Fintype.card I := by
  rw [Module.finrank_eq_card_basis (realImagBasis I).toBasis]
  simp [Fintype.card_sigma, Nat.mul_comm]

theorem weights_real_dimension (K : Type*) [LinearOrder K] [Fintype K] :
    Module.finrank ℝ (WeightSpace K) = Fintype.card K * (Fintype.card K-1) := by
  have hc : Fintype.card (Upper K) = (Fintype.card K).choose 2 := by
    rw [Fintype.card_subtype]
    simpa using (Finset.card_product_filter_lt (s := (univ : Finset K)))
  rw [Module.finrank_eq_card_basis (weightBasis K).toBasis]
  simp only [Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hc]
  cases h : Fintype.card K with
  | zero => norm_num
  | succ n => simpa using (Nat.add_one_mul_choose_eq n 1).symm

end QECSphereMoments
