import FiveQubit.Dual
import FiveQubit.Gates
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The normalized partial-transpose kernel (End Matter, Appendix B)

The mean and difference form an explicit equivalence on two positions.
The rank-one projector and parity kernel use the standard additive
character, including the sign of the Fourier frequency.
-/

namespace FiveQubit.Parity
noncomputable section
open Gates FiveQubit.Dual Matrix Finset ZMod AddChar
open scoped ComplexConjugate ComplexOrder

def dot (b r : Site) : F := b.1 * r.1 + b.2 * r.2

private theorem dot_sub (b r s : Site) : dot b (r - s) = dot b r + -dot b s := by
  unfold dot
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

private theorem half_two : (3 : Site) * 2 = 1 := by decide

private theorem cancel_two {u v : Site} (h : 2*u = 2*v) : u = v := by
  have hh := congrArg (fun x : Site => 3*x) h
  simpa only [← mul_assoc, half_two, one_mul] using hh

/-- Three is the inverse of two in each position coordinate. -/
def coord : (Site × Site) ≃ (Site × Site) where
  toFun r := (3*(r.1+r.2),r.1-r.2)
  invFun p := (p.1+3*p.2,p.1-3*p.2)
  left_inv r := by
    apply Prod.ext <;> dsimp
    · calc
        _ = 3 * 2 * r.1 := by ring
        _ = _ := by rw [half_two, one_mul]
    · calc
        _ = 3 * 2 * r.2 := by ring
        _ = _ := by rw [half_two, one_mul]
  right_inv p := by
    apply Prod.ext <;> dsimp
    · calc
        _ = 3 * 2 * p.1 := by ring
        _ = _ := by rw [half_two, one_mul]
    · calc
        _ = 3 * 2 * p.2 := by ring
        _ = _ := by rw [half_two, one_mul]

def omega (a b : Site) (p : Site × Site) : ℂ :=
  if p.2 = p.1-a then stdAddChar (dot b p.1) / 5 else 0

def L (a b : Site) : Matrix Site Site ℂ :=
  Matrix.of fun i j => if i = 2*a-j then stdAddChar (dot b (j-a)) / 5 else 0

private theorem support (a s u r v : Site) :
    u = r-a ∧ v = s-a ↔ 3*(s+u) = 3*(r+v) ∧ s-u = 2*a-(r-v) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring
  · rintro ⟨h,h'⟩
    have hs : s+u = r+v := by
      have he := congrArg (fun x : Site => 2*x) h
      simpa only [← mul_assoc, show (2 : Site) * 3 = 1 by rw [mul_comm, half_two], one_mul] using he
    constructor
    · apply cancel_two
      linear_combination hs - h'
    · apply cancel_two
      linear_combination -hs - h'

/-- Entrywise form of the identity (|Ω⟩⟨Ω|)^T₁ = I ⊗ L / 5. -/
theorem pt_omega (a b : Site) (x y : Site × Site) :
    pt (projector (omega a b)) x y =
    if (coord x).1 = (coord y).1 then L a b (coord x).2 (coord y).2 / 5 else 0 := by
  rcases x with ⟨s,u⟩
  rcases y with ⟨r,v⟩
  simp only [pt, projector, omega, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, coord,
    Equiv.coe_fn_mk, L, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    ite_div, zero_div, ← ite_and, ← support]
  by_cases h : u = r-a ∧ v = s-a
  · have he : r-v-a = r-s := by rw [h.2]; ring
    rw [ite_eq_left h.symm, ite_eq_left h, he, dot_sub, map_add_eq_mul, star_div₀, star_phase, star_ofNat]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (And.symm h'))]

theorem hermitian (a b : Site) : (L a b).IsHermitian := by
  apply Matrix.ext
  intro i j
  have he : j = 2*a-i ↔ i = 2*a-j := by constructor <;> intro h <;> linear_combination h
  simp only [Matrix.conjTranspose_apply, L, Matrix.of_apply, he, apply_ite star, star_zero]
  split_ifs with h
  · have hd : dot b (j-a) = - dot b (i-a) := by
      rw [h]
      unfold dot
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_ofNat, Prod.snd_ofNat]
      ring
    rw [hd, star_div₀, star_phase, star_ofNat]
  · rfl

/-- Squared Hilbert--Schmidt norm in matrix-entry coordinates. -/
def hs2 {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem hs2_L (a b : Site) : hs2 (L a b) = 1 := by
  unfold hs2
  rw [sum_comm]
  have norm (z : F) : ‖stdAddChar z‖ = 1 := Circle.norm_coe _
  simp only [L, Matrix.of_apply, apply_ite Norm.norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    norm_div, norm, sum_ite_eq', mem_univ, ite_true]
  norm_num [Site, F, ZMod.card]

variable {W I J : Type} [Fintype W] [Fintype I] [Fintype J]

/-- Contract the two difference indices in the signed block. -/
def kernel (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ) : Matrix W W ℂ :=
  Matrix.of fun u v => ∑ i, ∑ j, star (L a b i j) * C (i,u) (j,v)

/-- Equation (36) includes a final compression by P. -/
def contract (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ) (P : Matrix W I ℂ) :=
  Pᴴ * kernel a b C * P

omit [Fintype W] in
private theorem kernel_entry (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ) (u v : W) :
    ‖kernel a b C u v‖^2 ≤ ∑ i : Site, ∑ j : Site, ‖C (i,u) (j,v)‖^2 := by
  let f := fun p : Site × Site => ‖L a b p.1 p.2‖
  let g := fun p : Site × Site => ‖C (p.1,u) (p.2,v)‖
  have hf : (∑ p, f p ^ 2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hs2_L a b
  have hfg := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hf, one_mul] at hfg
  have h : ‖kernel a b C u v‖ ≤ ∑ p, f p * g p := by
    have ht := norm_sum_le (univ : Finset (Site × Site))
      (fun p => star (L a b p.1 p.2) * C (p.1,u) (p.2,v))
    simpa only [kernel, Matrix.of_apply, Fintype.sum_prod_type, norm_mul, norm_star, f, g] using ht
  have hh := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hfg
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem kernel_contraction (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ) :
    hs2 (kernel a b C) ≤ hs2 C := by
  unfold hs2
  apply le_trans (sum_le_sum (fun u _ => sum_le_sum (fun v _ => kernel_entry a b C u v)))
  have split (f : Site × W → ℝ) : ∑ p, f p = ∑ i, ∑ u, f (i,u) := Fintype.sum_prod_type f
  simp only [split]
  apply le_of_eq
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

private theorem hs2_trace (A : Matrix I J ℂ) :
    hs2 A = (Aᴴ * A).trace.re := by
  unfold hs2
  rw [sum_comm]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem hs2_star (A : Matrix I J ℂ) : hs2 Aᴴ = hs2 A := by
  unfold hs2
  rw [sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

private theorem hs2_left [DecidableEq W] [DecidableEq I] (P : Matrix W I ℂ)
    (hP : Pᴴ * P = 1) (X : Matrix W J ℂ) : hs2 (Pᴴ * X) ≤ hs2 X := by
  let R := (1 : Matrix W W ℂ) - P * Pᴴ
  have hid : Rᴴ * R = R := by
    unfold R
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_assoc P Pᴴ (P * Pᴴ), ← Matrix.mul_assoc Pᴴ P Pᴴ, hP,
      Matrix.one_mul, sub_self, sub_zero]
  have hpos : R.PosSemidef := hid ▸ posSemidef_conjTranspose_mul_self R
  have h := (Complex.nonneg_iff.mp (hpos.conjTranspose_mul_mul_same X).trace_nonneg).1
  rw [hs2_trace, hs2_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  unfold R at h
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  simp only [Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

/-- A column isometry cannot increase the Hilbert--Schmidt error in (36). -/
theorem contract_contraction [DecidableEq W] [DecidableEq I] (a b : Site)
    (C : Matrix (Site × W) (Site × W) ℂ) (P : Matrix W I ℂ) (hP : Pᴴ * P = 1) :
    hs2 (contract a b C P) ≤ hs2 C := by
  have h := hs2_left P hP (Pᴴ * kernel a b C)ᴴ
  rw [← Matrix.conjTranspose_mul, hs2_star, hs2_star] at h
  exact h.trans ((hs2_left P hP (kernel a b C)).trans (kernel_contraction a b C))

end
end FiveQubit.Parity

