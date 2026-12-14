import FiveQubit.Pair
import FiveQubit.Readout

/-! The covariance and partial trace formula on a basis of physical Weyl operators. -/
noncomputable section
namespace FiveQubit.Gates
open Matrix Finset ZMod AddChar FiveQubit.Readout
open FiveQubit.Geometry (weyl flag bar num den support branchB branchE outB outE perm)
open scoped Kronecker

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def ofFin (i : Geometry.Flag) : Flag := i

theorem coordinates_eq : ∀ i : Geometry.Flag, coordinates (ofFin i) = flag i := by decide +kernel

private def weight (t : Site) : ℂ := if t.2 = 0 then 1 else scale 5

theorem gate_entry (i : Geometry.Flag) (j x : F) :
    gate (ofFin i) j x = if support (flag i) j x then
        weight (flag i) * stdAddChar (num (flag i) j x / den (flag i))
      else 0 := by
  simp only [gate, Matrix.of_apply, coordinates_eq]
  by_cases h : (flag i).2 = 0 <;>
    simp [h, support, weight, num, den, exponent, sq]

theorem gate_cov (i : Geometry.Flag) (z : Site) (j h : F) :
    let c := Geometry.mul (bar (flag i)) z
    gate (ofFin i) (j+c.1) (h+z.1) * stdAddChar (weyl z.1 (2*z.2) h) =
      stdAddChar (weyl c.1 (2*c.2) j) * gate (ofFin i) j h := by
  intro c
  rw [gate_entry, gate_entry]
  have hs := Geometry.gate_support i z (j+c.1) h
  change support (flag i) (j+c.1) (h+z.1) ↔ support (flag i) (j+c.1-c.1) h at hs
  rw [add_sub_cancel_right] at hs
  by_cases hi : support (flag i) (j+c.1) (h+z.1)
  · rw [ite_eq_left hi, ite_eq_left (hs.mp hi)]
    have hp := Geometry.gate_phase i z (j+c.1) h hi
    change num (flag i) (j+c.1) (h+z.1) + den (flag i)*weyl z.1 (2*z.2) h = num (flag i) (j+c.1-c.1) h +
        den (flag i) * weyl c.1 (2*c.2) (j+c.1-c.1) at hp
    rw [add_sub_cancel_right] at hp
    have hx : num (flag i) (j+c.1) (h+z.1) / den (flag i) + weyl z.1 (2*z.2) h =
        num (flag i) j h / den (flag i) + weyl c.1 (2*c.2) j := by
      apply mul_left_cancel₀ (Geometry.den_ne i)
      rw [mul_add, mul_add, mul_div_cancel₀ _ (Geometry.den_ne i),
        mul_div_cancel₀ _ (Geometry.den_ne i)]
      exact hp
    rw [mul_assoc, ← map_add_eq_mul, hx, map_add_eq_mul]
    ring
  · rw [ite_eq_right hi, ite_eq_right (mt hs.mpr hi), zero_mul, mul_zero]

/-- A pair of Weyls with unscaled momenta. -/
def T (u v : Site) : Matrix Site Site ℂ := Matrix.of fun y x =>
  if y = (x.1 + u.1,x.2 + v.1) then
      stdAddChar (weyl u.1 u.2 x.1 + weyl v.1 v.2 x.2)
  else 0

private theorem T_mul (u v : Site) (A : Matrix Site Site ℂ) (s x : Site) :
    (T u v * A) (s.1+u.1,s.2+v.1) x =
    stdAddChar (weyl u.1 u.2 s.1 + weyl v.1 v.2 s.2) * A s x := by
  have heq (r : Site) :
      (s.1+u.1,s.2+v.1) = (r.1+u.1,r.2+v.1) ↔ s = r := by
    simp [Prod.ext_iff]
  simp only [Matrix.mul_apply, T, Matrix.of_apply, heq, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true]

private theorem mul_V (u z : Site) (A : Matrix Site Site ℂ) (s x : Site) :
    (A * V u z) s x =
      A s (x.1+u.1,x.2+z.1) * stdAddChar (weyl u.1 u.2 x.1 + weyl z.1 (2*z.2) x.2) := by
  simp only [Matrix.mul_apply, V, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true]

private theorem U_perm (i : Geometry.Flag) (r j : F) (x : Site) :
    U (ofFin i) (perm r j) x = if r = x.1 then gate (ofFin i) j x.2 else 0 := by
  change U (ofFin i) (mix (r,j)) x = _
  rw [U, Matrix.of_apply, Equiv.symm_apply_apply]

theorem U_cov (i : Geometry.Flag) (u z : Site) :
    U (ofFin i) * V u z = T (branchB i u z) (branchE i u z) * U (ofFin i) := by
  let c := Geometry.mul (bar (flag i)) z
  ext y x
  let r := (mix.symm y).1 - u.1
  let j := (mix.symm y).2 - c.1
  have hy : y = perm (r+u.1) (j+c.1) := by
    change y = mix (r+u.1,j+c.1)
    simp [r,j]
  rw [hy, mul_V, U_perm, Geometry.perm_shift]
  unfold branchB branchE
  rw [T_mul, U_perm, ← Geometry.perm_weyl]
  change (if r+u.1 = x.1+u.1 then gate (ofFin i) (j+c.1) (x.2+z.1) else 0) *
      stdAddChar (weyl u.1 u.2 x.1 + weyl z.1 (2*z.2) x.2) =
    stdAddChar (weyl u.1 u.2 r + weyl c.1 (2*c.2) j) *
      (if r = x.1 then gate (ofFin i) j x.2 else 0)
  simp only [add_left_inj]
  by_cases hr : r = x.1
  · rw [ite_eq_left hr, ite_eq_left hr, hr, map_add_eq_mul, map_add_eq_mul]
    have h := gate_cov i z j x.2
    change gate (ofFin i) (j+c.1) (x.2+z.1) * stdAddChar (weyl z.1 (2*z.2) x.2) =
        stdAddChar (weyl c.1 (2*c.2) j) * gate (ofFin i) j x.2 at h
    rw [mul_left_comm, h, mul_assoc]
  · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, mul_zero]

theorem U_conj_V (i : Geometry.Flag) (u z : Site) :
    U (ofFin i) * V u z * (U (ofFin i))ᴴ = T (branchB i u z) (branchE i u z) := by
  rw [U_cov, Matrix.mul_assoc, U_coisometry, Matrix.mul_one]

def singleW (u : Site) (x y : F) : ℂ :=
  if x = y + u.1 then stdAddChar (weyl u.1 u.2 y) else 0

theorem partial_T (u v : Site) (x y : F) :
    (∑ e : F, T u v (x,e) (y,e)) =
    if v = (0,0) then (5 : ℂ) * singleW u x y else 0 := by
  by_cases hv : v.1 = 0
  · have he (e : F) : weyl 0 v.2 e = v.2 * e := by simp [weyl]
    by_cases hx : x = y + u.1
    · simp only [T, Matrix.of_apply, hv, add_zero, and_true, he, hx,
        ite_true, map_add_eq_mul, ← Finset.mul_sum, character_sum, singleW,
        Prod.ext_iff, true_and, Nat.cast_ofNat]
      split <;> ring
    · simp [T, hx, singleW]
  · have he (e : F) : e ≠ e + v.1 := fun h => hv (by exact (add_eq_left.mp h.symm))
    simp [T,he,hv,Prod.ext_iff]

theorem partial_U (i : Geometry.Flag) (u z : Site) (x y : F) :
    (∑ e : F, T (branchB i u z) (branchE i u z) (x,e) (y,e)) =
    if z = Geometry.mul (flag i) u then (5 : ℂ) * singleW (u.1,3*u.2) x y else 0 := by
  simp only [partial_T, Geometry.retained_plane]
  split
  · subst z
    rw [Geometry.retained_label]
  · rfl

theorem W_product (u v x y : Site) :
    W u v x y =
      singleW (u.1,3*u.2) x.1 y.1 * singleW (v.1,3*v.2) x.2 y.2 := by
  simp only [W, singleW, Matrix.of_apply, Prod.ext_iff, map_add_eq_mul]
  split_ifs <;> simp_all

theorem output_V (i j : Geometry.Flag) (u z v z' : Site) :
    branch (ofFin i,ofFin j) (V u z ⊗ₖ V v z') = if z = Geometry.mul (flag i) u ∧
      z' = Geometry.mul (flag j) v then (25 : ℂ) • W u v else 0 := by
  unfold branch U₂
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, U_conj_V]
  ext x y
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, reorder, Equiv.coe_fn_mk, kronecker_apply,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [partial_U, partial_U]
  split_ifs <;> simp_all [W_product]
  ring

#print axioms U_cov
#print axioms output_V
end FiveQubit.Gates
