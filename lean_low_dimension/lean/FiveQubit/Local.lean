import FiveQubit.Joint

/-!
# Projective measurement of one retained Weyl
For any physical label u, use the five spectral projectors of W(q,p/2).
All sums, products and adjoints in the resolution of the identity are
proved for the concrete five-dimensional matrices.
-/
noncomputable section
namespace FiveQubit.Local
open FiveQubit.Geometry ZMod AddChar Finset
open scoped Matrix Kronecker ComplexOrder

def D (u : K) (a : F) : Matrix F F ℂ :=
  Matrix.of fun y x => Gates.singleW (a*u.1, 3*(a*u.2)) y x

def P (u : K) (c : F) : Matrix F F ℂ :=
  (5:ℂ)⁻¹ • ∑ a : F, stdAddChar (-(a*c)) • D u a

private theorem exponent_add (a b q p x : F) :
    weyl (a*q) (3*(a*p)) (x+b*q) + weyl (b*q) (3*(b*p)) x =
    weyl ((a+b)*q) (3*((a+b)*p)) x := by
  apply twice_inj
  rw [mul_add, twice_weyl, twice_weyl, twice_weyl]
  ring

theorem D_add (u : K) (a b : F) : D u a * D u b = D u (a+b) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [D, Matrix.of_apply, Gates.singleW, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [ite_mul,zero_mul]
  rw [show x + b*u.1 + a*u.1 = x + (a+b)*u.1 by ring,
    ← map_add_eq_mul, exponent_add]

theorem D_zero (u : K) : D u 0 = 1 := by
  ext y x
  simp [D,Gates.singleW,weyl, Matrix.one_apply]

private theorem exponent_neg (a q p x : F) :
    weyl (-a*q) (3*(-a*p)) (x+a*q) = -weyl (a*q) (3*(a*p)) x := by
  apply twice_inj
  rw [mul_neg, twice_weyl, twice_weyl]
  ring

theorem D_star (u : K) (a : F) : (D u a)ᴴ = D u (-a) := by
  ext y x
  simp only [D, Matrix.conjTranspose_apply, Matrix.of_apply, Gates.singleW]
  have h : y = x + -a * u.1 ↔ x = y + a*u.1 := by
    rw [neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  by_cases he : x = y + a*u.1
  · rw [ite_eq_left he, ite_eq_left (h.mpr he), Gates.star_phase, he, exponent_neg]
  · rw [ite_eq_right he, ite_eq_right (mt h.mp he), star_zero]

private def neg : F ≃ F where
  toFun x := -x
  invFun x := -x
  left_inv _ := neg_neg _
  right_inv _ := neg_neg _

theorem P_star (u : K) (c : F) : (P u c)ᴴ = P u c := by
  unfold P
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hs : star (5:ℂ)⁻¹ = (5:ℂ)⁻¹ := by simp
  rw [hs]
  simp only [Matrix.conjTranspose_smul, D_star, Gates.star_phase]
  conv_rhs => rw [← Equiv.sum_comp neg (fun a => stdAddChar (-(a*c)) • D u a)]
  simp [neg]

private def shift (b : F) : F ≃ F where
  toFun a := a+b
  invFun a := a-b
  left_inv a := by ring
  right_inv a := by ring

theorem P_eigen (u : K) (c b : F) :
    P u c * D u b = stdAddChar (b*c) • P u c := by
  unfold P
  rw [smul_mul_assoc, Finset.sum_mul, smul_comm (stdAddChar (b*c)) (5:ℂ)⁻¹]
  conv_rhs => rw [← Equiv.sum_comp (shift b) (fun a => stdAddChar (-(a*c)) • D u a)]
  simp only [smul_mul_assoc, D_add, smul_sum, smul_smul, shift, Equiv.coe_fn_mk,
    ← map_add_eq_mul, show ∀ a, b*c + -((a+b)*c) = -(a*c) by intro; ring]

theorem P_sum (u : K) : ∑ c, P u c = 1 := by
  unfold P
  rw [← smul_sum, sum_comm]
  simp_rw [← sum_smul, ← neg_mul, Gates.character_sum]
  simp only [neg_eq_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true,
    D_zero, Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ (by norm_num : (5:ℂ) ≠ 0), one_smul]

theorem P_orthogonal (u : K) (c d : F) :
    P u c * P u d = if c = d then P u c else 0 := by
  change P u c * ((5:ℂ)⁻¹ • ∑ a : F, stdAddChar (-(a*d)) • D u a) =
    if c = d then P u c else 0
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_smul_comm, P_eigen, smul_smul, ← map_add_eq_mul,
    show ∀ a, -(a*d) + a*c = (c-d)*a by intro; ring]
  rw [← sum_smul, Gates.character_sum]
  by_cases h : c=d
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h, Nat.cast_ofNat,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, zero_smul, smul_zero]

theorem P_positive (u : K) (c : F) : (P u c).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (P u c)
  rw [P_star, P_orthogonal, ite_eq_left rfl] at h
  exact h

#print axioms P_sum
#print axioms P_orthogonal
#print axioms P_positive
end FiveQubit.Local

