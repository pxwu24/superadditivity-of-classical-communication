import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

noncomputable section
namespace QECSphereMoments
open Finset Set Real MeasureTheory

/-- Product D(D+2)...(D+2b-2); D=1 gives the odd double factorial. -/
def ladder (D b : ℕ) := ∏ j ∈ range b, (D+2*j)

theorem ladder_pos {D : ℕ} (h : 0<D) (b : ℕ) : 0 < ladder D b :=
  Finset.prod_pos fun _ _ ↦ by omega

theorem gamma_step (D b : ℕ) (hD : 0<D) :
    Gamma (((D:ℝ)+2*b)/2) = Gamma ((D:ℝ)/2) * (ladder D b : ℝ) / 2^b := by
  induction b with
  | zero => simp [ladder]
  | succ b ih =>
    rw [show ((D:ℝ)+2*(b+1:ℕ))/2 = ((D:ℝ)+2*b)/2 + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity),ih]
    unfold ladder
    rw [Finset.prod_range_succ,pow_succ]
    push_cast
    ring

def scalarMoment (p : ℕ) := ∫ x : ℝ, x^p * exp (-x^2)

theorem halfLine (p : ℕ) :
    (∫ x : ℝ in Ioi 0, x^p * exp (-x^2)) = (1/2:ℝ)*Gamma (((p:ℝ)+1)/2) := by
  have hh := integral_rpow_mul_exp_neg_rpow (p := (2:ℝ)) (q := (p:ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) p])
  simpa only [show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.rpow_natCast] using hh

theorem scalar_even (b : ℕ) : scalarMoment (2*b) = Gamma (1/2) * (ladder 1 b : ℝ) / 2^b := by
  have he (x : ℝ) : |x|^(2*b) = x^(2*b) := by rw [pow_mul,pow_mul,sq_abs]
  have hh := integral_comp_abs (f:=fun x ↦ x^(2*b) * exp (-x^2))
  simp only [he,sq_abs,halfLine] at hh
  unfold scalarMoment
  rw [hh,show (↑(2*b:ℕ)+1:ℝ) = 1+2*(b:ℝ) by push_cast; ring]
  have hg := gamma_step 1 b (by decide)
  norm_num only [Nat.cast_one] at hg
  rw [hg]
  ring

theorem scalar_odd (p : ℕ) (hp : Odd p) : scalarMoment p = 0 := by
  have hh := integral_neg_eq_self (fun x : ℝ ↦ x^p * exp (-x^2)) volume
  simp only [hp.neg_pow,even_two.neg_pow,neg_mul,integral_neg] at hh
  unfold scalarMoment
  linarith

end QECSphereMoments
