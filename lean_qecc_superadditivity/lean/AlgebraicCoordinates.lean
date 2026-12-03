import AlgebraicFunctions
import SphereCoordinateBases
import ObjectivePolynomial

namespace QECC.Algebraic
open MvPolynomial Finset QECDetector QECSphereMoments Metric
noncomputable section
variable {K D : Type*} [Fintype K] [LinearOrder K] [Fintype D]
abbrev Variables (K D : Type*) [LT K] := ((p : Upper K) × Fin 2) ⊕ ((i : D) × Fin 2)
abbrev Domain (K D : Type*) [Fintype K] [Fintype D] := QECC.Construction.Angles K D

def coords (s : Domain K D) : Variables K D → ℂ :=
  Sum.elim (fun i => ((weightBasis K).repr s.1.val i : ℂ)) (fun j => ((realImagBasis D).repr s.2.val j : ℂ))
local notation "R" => represented (coords (K:=K) (D:=D))

theorem imag_alg : Complex.I ∈ numbers ℂ := by
  apply IsAlgebraic.of_pow (by decide : 0<2)
  rw [Complex.I_sq]
  exact (numbers ℂ).neg_mem (numbers ℂ).one_mem
theorem sqrt_two_alg : (Real.sqrt 2 : ℂ) ∈ numbers ℂ := by
  apply ofReal
  apply IsAlgebraic.of_pow (by decide : 0<2)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact natCast_mem (numbers ℝ) 2

theorem coord_vector (i : D) :
    (fun s : Domain K D => s.2.val i) ∈ R ∧ (fun s : Domain K D => star (s.2.val i)) ∈ R := by
  have r := rep_var (coords (K:=K) (D:=D)) (.inr ⟨i,0⟩)
  have y := rep_var (coords (K:=K) (D:=D)) (.inr ⟨i,1⟩)
  have b := (R).mul_mem y (rep_const _ imag_alg)
  constructor
  · convert (R).add_mem r b using 1
    funext s
    change _ = ((realImagBasis D).repr s.2.val ⟨i,0⟩ : ℂ) + ((realImagBasis D).repr s.2.val ⟨i,1⟩ : ℂ)*Complex.I
    rw [realImag_zero,realImag_one,Complex.re_add_im]
  · convert (R).sub_mem r b using 1
    funext s
    change _ = ((realImagBasis D).repr s.2.val ⟨i,0⟩ : ℂ) - ((realImagBasis D).repr s.2.val ⟨i,1⟩ : ℂ)*Complex.I
    rw [realImag_zero,realImag_one]
    apply Complex.ext <;> simp

theorem coord_upper (p : Upper K) :
    (fun s : Domain K D => s.1.val.val p.val) ∈ R ∧ (fun s : Domain K D => star (s.1.val.val p.val)) ∈ R := by
  let t : ℂ := (Real.sqrt 2 : ℝ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have r := rep_var (coords (K:=K) (D:=D)) (.inl ⟨p,0⟩)
  have y := rep_var (coords (K:=K) (D:=D)) (.inl ⟨p,1⟩)
  have b := (R).mul_mem y (rep_const _ imag_alg)
  have inv := rep_const (coords (K:=K) (D:=D)) ((numbers ℂ).inv_mem sqrt_two_alg)
  constructor
  · convert (R).mul_mem ((R).add_mem r b) inv using 1
    funext s
    change _ = (((weightBasis K).repr s.1.val ⟨p,0⟩:ℂ)+((weightBasis K).repr s.1.val ⟨p,1⟩:ℂ)*Complex.I)*t⁻¹
    rw [weight_real,weight_imag,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [ht]
    rw [← Complex.re_add_im (s.1.val.val p.val)] <;> simp [t] <;> ring
  · convert (R).mul_mem ((R).sub_mem r b) inv using 1
    funext s
    change _ = (((weightBasis K).repr s.1.val ⟨p,0⟩:ℂ)-((weightBasis K).repr s.1.val ⟨p,1⟩:ℂ)*Complex.I)*t⁻¹
    rw [weight_real,weight_imag,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [ht]
    apply Complex.ext <;> simp [t] <;> ring

theorem coord_matrix (i j : K) : (fun s : Domain K D => matrixOf s.1.val i j) ∈ R := by
  rcases lt_trichotomy i j with h|h|h
  · exact (coord_upper (D:=D) ⟨(i,j),h⟩).1
  · subst j
    simpa [matrixOf,fun (s : Domain K D) => s.1.val.property.2 i] using
      (rep_const (coords (K:=K) (D:=D)) (numbers ℂ).zero_mem)
  · convert (coord_upper (D:=D) ⟨(j,i),h⟩).2 using 1
    funext s; exact (s.1.val.property.1 i j).symm
end
end QECC.Algebraic
