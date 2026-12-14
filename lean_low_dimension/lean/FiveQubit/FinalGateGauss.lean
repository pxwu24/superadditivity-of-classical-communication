import FiveQubit.FinalGateDefs
import Mathlib.Tactic.LinearCombination

/-! The six powers of the Letter's gate, including the quadratic Gauss sum,
their signs and their correspondence with the field-indexed channel. -/
noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset ZMod AddChar
open scoped Real ComplexConjugate
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem sum5 (f : F → ℂ) :
    ∑ x, f x = f 0 + (f 1 + (f (-1) + (f 2 + f (-2)))) := by
  rw [show (univ : Finset F) = {0,1,-1,2,-2} by decide +kernel,
      sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton] <;> decide +kernel

private theorem pair_two :
    stdAddChar (2 : F) + stdAddChar (-2 : F) =
      -(1 + (Real.sqrt 5 : ℂ))/2 := by
  rw [← star_phase, Complex.star_def, Complex.add_conj]
  have re : (stdAddChar (2 : F)).re = -(1 + Real.sqrt 5) / 4 := by
    have hx : stdAddChar (2 : F) = Complex.exp (((π - π / 5 : ℝ) : ℂ) * Complex.I) := by
      rw [stdAddChar_apply, toCircle_apply, show (2 : F).val = 2 by decide]
      push_cast
      congr 1
      ring
    rw [hx,Complex.exp_ofReal_mul_I_re,Real.cos_pi_sub,Real.cos_pi_div_five]
    ring
  rw [re]
  push_cast
  ring

private theorem pair_one :
    stdAddChar (1 : F) + stdAddChar (-1 : F) =
      ((Real.sqrt 5 : ℂ) - 1)/2 := by
  have f := character_sum (1 : F)
  rw [sum5] at f
  simp only [one_mul, map_zero_eq_one, ite_eq_right (one_ne_zero : (1:F) ≠ 0)] at f
  rw [pair_two] at f
  linear_combination f

def eps (a : F) : ℂ := if a = 1 ∨ a = -1 then 1 else -1

private theorem gauss_zero (a : F) (ha : a ≠ 0) :
    ∑ h : F, stdAddChar (a*h^2) = eps a * (Real.sqrt 5 : ℂ) := by
  have calc1 (a : F) :
      ∑ h : F, stdAddChar (a*h^2) =
      1 + 2*(stdAddChar a + stdAddChar (-a)) := by
    rw [sum5,zero_pow (by decide : 2 ≠ 0),mul_zero,map_zero_eq_one,one_pow,mul_one,
      show (-1:F)^2=1 by decide, mul_one,show (2:F)^2=-1 by decide,
      show (-2:F)^2=-1 by decide, mul_neg_one]
    ring
  rw [calc1]
  have cases : ∀ x : F, x ≠ 0 → x=1 ∨ x=-1 ∨ x=2 ∨ x=-2 := by decide +kernel
  rcases cases a ha with rfl|rfl|rfl|rfl
  · rw [pair_one, show eps 1 = 1 by exact ite_eq_left (Or.inl rfl)]
    ring
  · rw [neg_neg,add_comm (stdAddChar (-1 : F)),pair_one,
       show eps (-1) = 1 by exact ite_eq_left (Or.inr rfl)]
    ring
  · rw [pair_two, show eps 2 = -1 by unfold eps; rw [ite_eq_right (by decide)]]
    ring
  · rw [neg_neg,add_comm (stdAddChar (-2 : F)),pair_two,
       show eps (-2) = -1 by unfold eps; rw [ite_eq_right (by decide)]]
    ring

theorem gauss (a b : F) (ha : a ≠ 0) :
    ∑ h : F, stdAddChar (a*h^2+b*h) =
      eps a * (Real.sqrt 5 : ℂ) * stdAddChar (-(b^2)/(4*a)) := by
  have shift : ∀ a b h : F, a ≠ 0 →
      a*h^2+b*h = a*(h+b/(2*a))^2 + -(b^2)/(4*a) := by decide +kernel
  rw [← gauss_zero a ha, ← Equiv.sum_comp (Equiv.addRight (b/(2*a))) (fun x => stdAddChar (a*x^2)),sum_mul]
  apply sum_congr rfl
  intro h _
  rw [shift a b h ha,map_add_eq_mul]
  rfl

theorem scale_cancel : scale 5 * (Real.sqrt 5 : ℂ) = 1 := by
  norm_num [scale]

theorem square (y t : F) :
    (J^2) y t = scale 5 * stdAddChar (-2*(y^2-y*t+t^2)) := by
  have h0 : ∀ y t h : F, 2*(y^2+y*h+h^2)+2*(h^2+h*t+t^2) =
      (2*y^2+2*t^2) + (4*h^2+2*(y+t)*h) := by intros; ring
  have h1 : ∀ y t : F, 2*y^2+2*t^2 + -((2*(y+t))^2)/(4*4) =
      -2*(y^2-y*t+t^2) := by decide +kernel
  have hh (h : F) : J y h * J h t =
      (scale 5 * scale 5 * stdAddChar (2*y^2+2*t^2)) * stdAddChar (4*h^2+2*(y+t)*h) := by
    unfold J
    simp only [Matrix.of_apply]
    rw [mul_mul_mul_comm,← map_add_eq_mul,h0,map_add_eq_mul]
    ring
  rw [sq, Matrix.mul_apply]
  simp only [hh,← Finset.mul_sum]
  rw [gauss 4 _ (by decide), ← h1 y t, map_add_eq_mul _ (2*y^2+2*t^2) _]
  rw [show eps 4 = 1 by unfold eps; rw [ite_eq_left (Or.inr (by decide))]]
  linear_combination scale 5 * stdAddChar (2*y^2+2*t^2) *
       stdAddChar (-((2*(y+t))^2)/(4*4)) * scale_cancel

theorem cube (y t : F) : (J^3) y t = if y = -t then 1 else 0 := by
  have hh (h : F) : (J^2) y h * J h t =
      ((5 : ℂ)⁻¹ * stdAddChar (2*t^2-2*y^2)) * stdAddChar (2*(y+t)*h) := by
    rw [square, J, Matrix.of_apply,mul_mul_mul_comm,← map_add_eq_mul,
      show -2*(y^2-y*h+h^2)+2*(h^2+h*t+t^2)=(2*t^2-2*y^2)+2*(y+t)*h by ring,
      map_add_eq_mul]
    have ss : scale 5 * scale 5 = (5:ℂ)⁻¹ := by
      simpa [scale, Complex.star_def] using scale_sq 5
    rw [ss,← mul_assoc (5:ℂ)⁻¹]
  rw [show (3:ℕ)=2+1 by rfl,pow_succ,Matrix.mul_apply]
  simp only [hh, ← Finset.mul_sum, character_sum]
  by_cases he : y = -t
  · subst y; norm_num
  · have hn : 2*(y+t) ≠ 0 := mul_ne_zero (by decide) (mt eq_neg_of_add_eq_zero_left he)
    rw [ite_eq_right hn,ite_eq_right he,mul_zero]

theorem sixth : J^6 = 1 := by
  rw [show (6:ℕ) = 3+3 by rfl, pow_add]
  apply Matrix.ext
  intro y h
  simp [Matrix.mul_apply, Matrix.one_apply, cube]

end FiveQubit.FinalGate
