import FiveQubit.BernsteinDefs
import Mathlib.Tactic.LinearCombination

/-! A homogeneous certificate on two rays covers every distribution on
the segment connecting them, including endpoint spectra. -/
namespace FiveQubit.Bernstein

theorem fromCert (n m a b c e d x y : ℝ)
    (ha : n*a + m*c = d) (hb : n*b + m*e = d)
    (hd : 0 < d) (hm : 0 < m) (hab : a < b)
    (h : n*x + m*y = 1) (hl : a ≤ d*x) (hr : d*x ≤ b)
    (hc : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      0 ≤ Ch n m (a*s + b*t) (c*s + e*t) (d*s + d*t)) :
    0 ≤ cleared n m x y := by
  let s := b - d*x
  let t := d*x - a
  have hs : 0 ≤ s := sub_nonneg.mpr hr
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have h1 : d*s + d*t = d*(b-a) := by unfold s t; ring
  have h2 : a*s + b*t = d*(b-a)*x := by unfold s t; ring
  have h3 : c*s + e*t = d*(b-a)*y := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination s*ha + t*hb - (d*(b-a))*h - n*h2 + h1
  have H := hc s t hs ht
  rw [h1, h2, h3, Ch_scale] at H
  have hpos : 0 < b - a := sub_pos.mpr hab
  exact nonneg_of_mul_nonneg_right H (by positivity)

end FiveQubit.Bernstein
