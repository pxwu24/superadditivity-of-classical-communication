import FiveQubit.CubicDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic variation on the simplex

Keep the first and second elementary symmetric functions of three positive
entries fixed. The quintic is affine in their product. To prove strict
concavity of the entropy in that product we use a compact interpolation
t ↦ x log(1-t+tx) on [0,1] and the mean value theorem.
-/

namespace FiveQubit.Cubic
noncomputable section
set_option maxHeartbeats 4000000

/-- Newton's identities for the three moving entries. -/
private def newtonG (s p q d e : ℝ) : ℝ :=
  let p2 := s^2 - 2*p + d^2 + e^2
  let p3 := s^3 - 3*s*p + 3*q + d^3 + e^3
  let p4 := s^4 - 4*s^2*p + 2*p^2 + 4*s*q + d^4 + e^4
  let p5 := s^5 - 5*s^3*p + 5*s*p^2 + 5*(s^2-p)*q + d^5 + e^5
  (75787*p2 - 127580*p3 + 76641*p4 + 58795*p2^2 + 29267*p5 - 84425*p2*p3) / 10000

private theorem newton_eq (a b c d e : ℝ) :
    G a b c d e = newtonG (a+b+c) (a*b+a*c+b*c) (a*b*c) d e := by
  have h2 : a^2+b^2+c^2 = (a+b+c)^2 - 2*(a*b+a*c+b*c) := by ring
  have h3 : a^3+b^3+c^3 = (a+b+c)^3 - 3*(a+b+c)*(a*b+a*c+b*c) + 3*(a*b*c) := by ring
  have h4 : a^4+b^4+c^4 = (a+b+c)^4 - 4*(a+b+c)^2*(a*b+a*c+b*c) +
      2*(a*b+a*c+b*c)^2 + 4*(a+b+c)*(a*b*c) := by ring
  have h5 : a^5+b^5+c^5 = (a+b+c)^5 - 5*(a+b+c)^3*(a*b+a*c+b*c) +
      5*(a+b+c)*(a*b+a*c+b*c)^2 + 5*((a+b+c)^2-(a*b+a*c+b*c))*(a*b*c) := by ring
  unfold G newtonG
  rw [h2, h3, h4, h5]

private theorem newton_midpoint (s p q r k d e : ℝ) (h : r+k=2*q) :
    newtonG s p r d e + newtonG s p k d e = 2*newtonG s p q d e := by
  rw [show k = 2*q-r by linarith only [h]]
  unfold newtonG
  ring

/-- The degree-five correction contributes no midpoint error. -/
theorem G_midpoint {a b c l m n u v w d e : ℝ}
    (h1 : l+m+n=a+b+c) (h2 : l*m+l*n+m*n=a*b+a*c+b*c)
    (h3 : u+v+w=a+b+c) (h4 : u*v+u*w+v*w=a*b+a*c+b*c)
    (h5 : l*m*n + u*v*w = 2*(a*b*c)) :
    G l m n d e + G u v w d e = 2*G a b c d e := by
  rw [newton_eq, newton_eq, newton_eq, h1, h2, h3, h4]
  exact newton_midpoint _ _ _ _ _ _ _ h5

private def z (a t : ℝ) := 1 + t*(a-1)
private def f (a t : ℝ) := a*Real.log (z a t)
private def g (a t : ℝ) := a*((a-1)/z a t)
private def F (a b c t : ℝ) := f a t + f b t + f c t
private def F' (a b c t : ℝ) := g a t + g b t + g c t
private def Q (a b c t : ℝ) := z a t * z b t * z c t
private def P (a b c t : ℝ) := z a t*z b t + z a t*z c t + z b t*z c t

private theorem z_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < z a t := by
  rcases ht with ⟨ht0,ht1⟩
  rcases ht0.eq_or_lt with rfl | ht0
  · simp [z]
  unfold z
  linarith only [ht1, mul_pos ha ht0]

private theorem Q_pos {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < Q a b c t :=
  mul_pos (mul_pos (z_pos ha ht) (z_pos hb ht)) (z_pos hc ht)

private theorem P_pos {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < P a b c t := by
  have hza := z_pos ha ht
  have hzb := z_pos hb ht
  have hzc := z_pos hc ht
  unfold P
  positivity

private theorem f_deriv {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (f a) (g a t) t := by
  have hz : HasDerivAt (z a) (a-1) t := by
    have h := (hasDerivAt_const (x := t) (c := (1:ℝ))).add ((hasDerivAt_id' t).mul_const (a-1))
    simpa only [one_mul, zero_add] using! h
  exact (hz.log (z_pos ha ht).ne').const_mul a

private theorem F_deriv {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (F a b c) (F' a b c t) t :=
  ((f_deriv ha ht).add (f_deriv hb ht)).add (f_deriv hc ht)

private theorem Q_eq (a b c t : ℝ) :
    Q a b c t = (1-t)^3 + (1-t)^2*t*(a+b+c) + (1-t)*t^2*(a*b+a*c+b*c) + t^3*(a*b*c) := by
  unfold Q z
  ring

private theorem P_eq (a b c t : ℝ) :
    P a b c t = 3*(1-t)^2 + 2*(1-t)*t*(a+b+c) + t^2*(a*b+a*c+b*c) := by
  unfold P z
  ring

private theorem F'_eq {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t^2 * F' a b c t = t*(a+b+c)-3 + (1-t)*P a b c t / Q a b c t := by
  have hz (r : ℝ) (hr : 0 < r) : t^2 * g r t = t*r-1+(1-t)/z r t := by
    have h := z_pos hr ht
    unfold g
    field_simp
    unfold z
    ring
  unfold F'
  rw [mul_add, mul_add, hz a ha, hz b hb, hz c hc]
  have hza := z_pos ha ht
  have hzb := z_pos hb ht
  have hzc := z_pos hc ht
  unfold P Q
  field_simp
  ring

private theorem reciprocal {x y z k : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hk : 0 < k) (hm : x+y=2*z) (hn : x ≠ y) :
    2*(k/z) < k/x + k/y := by
  have h : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  field_simp
  rw [show z = (x+y)/2 by linarith only [hm]]
  linarith only [h]


/-- Two symmetric perturbations of the constant term of the cubic cannot
both fail to lower the objective. The last two entries are arbitrary. -/
theorem midpoint {a b c l m n u v w d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : l+m+n=a+b+c) (h2 : l*m+l*n+m*n=a*b+a*c+b*c)
    (h3 : u+v+w=a+b+c) (h4 : u*v+u*w+v*w=a*b+a*c+b*c)
    (h5 : l*m*n + u*v*w = 2*(a*b*c)) (h6 : l*m*n ≠ u*v*w) :
    obj l m n d e + obj u v w d e < 2*obj a b c d e := by
  let H := fun t => F l m n t + F u v w t - 2 * F a b c t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt H (F' l m n t + F' u v w t - 2 * F' a b c t) t :=
    ((F_deriv hl hm hn ht).add (F_deriv hu hv hw ht)).sub ((F_deriv ha hb hc ht).const_mul 2)
  have mono : StrictMonoOn H (Set.Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have htc : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
    rw [interior_Icc] at ht
    rcases ht with ⟨ht0,ht1⟩
    have hh : Q l m n t + Q u v w t = 2 * Q a b c t := by
      rw [Q_eq, Q_eq, Q_eq, h1, h2, h3, h4]
      rw [show u*v*w = 2*(a*b*c) - l*m*n by linarith only [h5]]
      ring
    have hne : Q l m n t ≠ Q u v w t := by
      rw [Q_eq, Q_eq, h1, h2, h3, h4]
      intro he
      exact h6 (mul_left_cancel₀ (pow_pos ht0 3).ne' (add_left_cancel he))
    have hp1 : P l m n t = P a b c t := by rw [P_eq, P_eq, h1, h2]
    have hp2 : P u v w t = P a b c t := by rw [P_eq, P_eq, h3, h4]
    have hrec := reciprocal (Q_pos hl hm hn htc) (Q_pos hu hv hw htc)
      (Q_pos ha hb hc htc) (mul_pos (sub_pos.mpr ht1) (P_pos ha hb hc htc)) hh hne
    have hea := F'_eq hl hm hn htc
    have heb := F'_eq hu hv hw htc
    rw [hp1, h1] at hea
    rw [hp2, h3] at heb
    rw [(hd t htc).deriv]
    apply pos_of_mul_pos_right _ (sq_nonneg t)
    linarith only [hrec, hea, heb, F'_eq ha hb hc htc]
  have he := mono (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_lt_one
  have hz (x : ℝ) : z x 1 = x := by unfold z; ring
  have hz0 (x : ℝ) : z x 0 = 1 := by simp [z]
  simp only [H, F, f, hz0, hz, Real.log_one, mul_zero, add_zero, sub_zero] at he
  unfold obj
  linarith only [he, G_midpoint (d := d) (e := e) h1 h2 h3 h4 h5]

end
end FiveQubit.Cubic

