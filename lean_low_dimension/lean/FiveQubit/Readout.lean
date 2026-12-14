import FiveQubit.Geometry
import FiveQubit.Gates

/-!
# Conditional Weyl sums in Eq. (21)
The matrix uses both retained outputs. For every direction the scaled
matrix is idempotent and the 25 messages sum to the identity. The
identification of this formula with the channel output is a separate step.
-/
noncomputable section
namespace FiveQubit.Readout

open FiveQubit.Geometry ZMod AddChar Finset

/-- Two input Weyls with physical labels u,z. -/
def V (u z : K) : Matrix K K ℂ :=
  Matrix.of fun y x => if y = (x.1+u.1, x.2+z.1) then
    stdAddChar (weyl u.1 u.2 x.1 + weyl z.1 (2*z.2) x.2)
  else 0

/-- Product of retained Weyls W(q,p/2) and W(q',p'/2), Eq. (20). -/
def W (u v : K) : Matrix K K ℂ := Matrix.of fun y x =>
  if y = (x.1+u.1, x.2+v.1) then
    stdAddChar (weyl u.1 (3*u.2) x.1 + weyl v.1 (3*v.2) x.2)
  else 0

/-- The proposed conditional output for message w and selected labels u,v. -/
def rho (u v w : K) : Matrix K K ℂ :=
  (25 : ℂ)⁻¹ • ∑ a : F, stdAddChar (-a * read u w) • W (scale a u) (scale a v)

private theorem exponent_add (a b q p x : F) :
    weyl (a*q) (3*(a*p)) (x+b*q) + weyl (b*q) (3*(b*p)) x =
    weyl ((a+b)*q) (3*((a+b)*p)) x := by
  apply twice_inj
  rw [mul_add, twice_weyl, twice_weyl, twice_weyl]
  ring

theorem W_add (a b : F) (u v : K) :
    W (scale a u) (scale a v) * W (scale b u) (scale b v) =
    W (scale (a+b) u) (scale (a+b) v) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [W, Matrix.of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [ite_mul, zero_mul]
  unfold scale
  dsimp only
  rw [show x.1 + b*u.1 + a*u.1 = x.1 + (a+b)*u.1 by ring,
      show x.2 + b*v.1 + a*v.1 = x.2 + (a+b)*v.1 by ring]
  rw [← map_add_eq_mul, add_add_add_comm, exponent_add, exponent_add]

theorem W_zero : W (0,0) (0,0) = 1 := by
  ext y x
  simp [W,weyl, Matrix.one_apply]

def term (u v w : K) (a : F) : Matrix K K ℂ :=
  stdAddChar (-a * read u w) • W (scale a u) (scale a v)

theorem term_add (a b : F) (u v w : K) :
    term u v w a * term u v w b = term u v w (a+b) := by
  unfold term
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, W_add, ← map_add_eq_mul,
    show -a * read u w + -b * read u w = -(a+b)*read u w by ring]

private def shift (a : F) : F ≃ F where
  toFun b := a+b
  invFun c := c-a
  left_inv b := by ring
  right_inv c := by ring

theorem sum_square (u v w : K) :
    (∑ a, term u v w a) * (∑ b, term u v w b) = (5 : ℂ) • (∑ b, term u v w b) := by
  rw [sum_mul]
  have row (a : F) : term u v w a * ∑ b, term u v w b = ∑ b, term u v w b := by
    rw [mul_sum]
    simp only [term_add]
    exact Equiv.sum_comp (shift a) (term u v w)
  simp only [row, sum_const, card_univ, ZMod.card]
  ext i j
  simp [nsmul_eq_mul]

theorem rho_square (u v w : K) :
    (5 : ℝ) • (rho u v w * rho u v w) = rho u v w := by
  change (5 : ℝ) • (((25 : ℂ)⁻¹ • ∑ a, term u v w a) *
    ((25 : ℂ)⁻¹ • ∑ a, term u v w a)) = ((25 : ℂ)⁻¹ • ∑ a, term u v w a)
  rw [smul_mul_assoc, mul_smul_comm, sum_square]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
  ring

private theorem orthogonality (a : F) (u : K) (hu : u ≠ (0,0)) :
    ∑ w : K, stdAddChar (-a * read u w) = if a = 0 then (25:ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha,Fintype.card_prod,ZMod.card]
  rw [ite_eq_right ha, Fintype.sum_prod_type]
  have sep (m n : F) : stdAddChar (-a * read u (m,n)) =
      stdAddChar (-a * u.2 * m) * stdAddChar (a * u.1 * n) := by
    rw [← map_add_eq_mul]
    congr 1
    simp only [Geometry.read]
    ring
  simp only [sep, ← Finset.mul_sum, ← Finset.sum_mul, Gates.character_sum]
  have h : -a * u.2 ≠ 0 ∨ a * u.1 ≠ 0 := by
    have h0 : ∀ (b : F) (t : K), b ≠ 0 → t ≠ (0,0) →
        -b * t.2 ≠ 0 ∨ b * t.1 ≠ 0 := by decide +kernel
    exact h0 a u ha hu
  rcases h with h|h
  · rw [ite_eq_right h,zero_mul]
  · rw [ite_eq_right h,mul_zero]

theorem rho_sum (u v : K) (hu : u ≠ (0,0)) : ∑ w, rho u v w = 1 := by
  unfold rho
  rw [← smul_sum, Finset.sum_comm]
  simp_rw [← sum_smul, fun a => orthogonality a u hu]
  simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  have hz (p : K) : scale 0 p = (0,0) := by simp [scale]
  rw [hz, hz, W_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The selected pair of retained labels for a given flag pair. -/
def partner (i j : Flag) : K := first (mul (flag i) (key i j))
def selected (i j : Flag) (w : K) : Matrix K K ℂ := rho (key i j) (partner i j) w

theorem selected_square (i j : Flag) (w : K) :
    (5 : ℝ) • (selected i j w * selected i j w) = selected i j w :=
  rho_square _ _ _

theorem selected_sum (i j : Flag) : ∑ w, selected i j w = 1 :=
  rho_sum _ _ (key_nonzero i j)

#print axioms rho_square
#print axioms rho_sum
end FiveQubit.Readout

