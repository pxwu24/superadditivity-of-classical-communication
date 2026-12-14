import FiveQubit.LogMinorantDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Order-eight lower approximation to the entropy summand

The proof uses monotonicity of N / D + log on the open positive ray.
It includes the endpoint x = 0 in the bound for -x log x. -/

namespace FiveQubit.LogMinorant

set_option maxHeartbeats 3000000

theorem D_pos {x : ℝ} (hx : 0 ≤ x) : 0 < D x := by
  unfold D
  positivity

noncomputable def dD (x : ℝ) : ℝ :=
  64 + 1568*x + 9408*x^2 + 19600*x^3 + 15680*x^4 + 4704*x^5 + 448*x^6 + 8*x^7

noncomputable def dN (x : ℝ) : ℝ :=
  (85632 + 1251264*x + 3556224*x^2 - 5927040*x^4 - 3753792*x^5 -
   599424*x^6 - 18264*x^7) / 420

theorem hasDeriv_D (x : ℝ) : HasDerivAt D (dD x) x := by
  have h := hasDerivAt_const (x := x) (c := (1 : ℝ))
  have h := h.add ((hasDerivAt_id' x).const_mul 64)
  have h := h.add ((hasDerivAt_pow 2 x).const_mul 784)
  have h := h.add ((hasDerivAt_pow 3 x).const_mul 3136)
  have h := h.add ((hasDerivAt_pow 4 x).const_mul 4900)
  have h := h.add ((hasDerivAt_pow 5 x).const_mul 3136)
  have h := h.add ((hasDerivAt_pow 6 x).const_mul 784)
  have h := h.add ((hasDerivAt_pow 7 x).const_mul 64)
  have h := h.add (hasDerivAt_pow 8 x)
  unfold dD
  convert h using 1
  · rfl
  · norm_num
    ring

theorem hasDeriv_N (x : ℝ) : HasDerivAt N (dN x) x := by
  have h := hasDerivAt_const (x := x) (c := (2283 : ℝ))
  have h := h.add ((hasDerivAt_id' x).const_mul 85632)
  have h := h.add ((hasDerivAt_pow 2 x).const_mul 625632)
  have h := h.add ((hasDerivAt_pow 3 x).const_mul 1185408)
  have h := h.sub ((hasDerivAt_pow 5 x).const_mul 1185408)
  have h := h.sub ((hasDerivAt_pow 6 x).const_mul 625632)
  have h := h.sub ((hasDerivAt_pow 7 x).const_mul 85632)
  have h := h.sub ((hasDerivAt_pow 8 x).const_mul 2283)
  have h := h.div_const 420
  unfold dN
  convert h using 1
  · rfl
  · norm_num
    ring

/-- The exact derivative numerator, a polynomial identity of degree 16. -/
theorem polynomial_identity (x : ℝ) :
    D x ^ 2 + x * (dN x * D x - N x * dD x) = (1 - x)^16 := by
  unfold D N dD dN
  ring

theorem error_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => N z / D z + Real.log z)
      ((1 - x)^16 / (x * D x ^ 2)) x := by
  have hd := D_pos hx.le
  have h := ((hasDeriv_N x).div (hasDeriv_D x) hd.ne').add (Real.hasDerivAt_log hx.ne')
  rw [← polynomial_identity]
  convert h using 1
  field_simp
  ring

theorem error_monotone :
    MonotoneOn (fun z => N z / D z + Real.log z) (Set.Ioi (0 : ℝ)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
    (f' := fun x => (1 - x)^16 / (x * D x ^ 2))
  · exact fun _ hx => (error_deriv hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (error_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    exact div_nonneg (by positivity) (by positivity)

theorem log_minorant {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    N x / D x ≤ - Real.log x := by
  have h := error_monotone (show x ∈ Set.Ioi (0:ℝ) from h0)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1)) h1
  have hN : N 1 = 0 := by norm_num [N]
  simp only [hN, Real.log_one, zero_div, add_zero] at h
  linarith only [h]

theorem minorant {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * N x / D x ≤ -x * Real.log x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  simpa only [mul_div_assoc, mul_neg, neg_mul] using
    mul_le_mul_of_nonneg_left (log_minorant h h1) h0

/-- Combine the pair of log bounds with the cleared polynomial inequality.
The real number G is the quintic evaluated on this spectrum. -/
theorem two_value_bound {n m x y G : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hx : 0 ≤ x) (hxy : x ≤ y) (h : n*x + m*y = 1)
    (hc : 0 ≤ n*x*N x*D y + m*y*N y*D x + (G - 284849/100000)*D x*D y) :
    284849/100000 ≤ n*(-x * Real.log x) + m*(-y * Real.log y) + G := by
  have hy := hx.trans hxy
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hy1 : y ≤ 1 := by
    calc
      y ≤ m*y := le_mul_of_one_le_left hy hm
      _ ≤ n*x + m*y := le_add_of_nonneg_left (mul_nonneg hn0 hx)
      _ = 1 := h
  have hd1 := D_pos hx
  have hd2 := D_pos hy
  have hclear : 0 ≤ n*(x*N x / D x) + m*(y*N y / D y) + (G - 284849/100000) := by
    apply nonneg_of_mul_nonneg_left _ (mul_pos hd1 hd2)
    convert hc using 1
    field_simp
  linarith only [hclear, mul_le_mul_of_nonneg_left (minorant hx (hxy.trans hy1)) hn0,
    mul_le_mul_of_nonneg_left (minorant hy hy1) hm0]

end FiveQubit.LogMinorant

