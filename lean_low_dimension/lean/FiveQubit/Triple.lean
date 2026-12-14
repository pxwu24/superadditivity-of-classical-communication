import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Cubic perturbation on a face of the probability simplex

For three distinct positive entries we find two positive triples preserving
their sum and second elementary symmetric function. Their products lie
symmetrically on opposite sides of the original product. The proof by
three disjoint intervals does not assume continuity of a choice of roots.
-/

namespace FiveQubit.Triple

private theorem divided_difference {a b c x y t : ℝ} (h : x < y)
    (hx : (x-a)*(x-b)*(x-c) = t) (hy : (y-a)*(y-b)*(y-c) = t) :
    x^2 + x*y + y^2 - (a+b+c)*(x+y) + (a*b+a*c+b*c) = 0 := by
  apply (mul_eq_zero.mp (show (x-y) *
      (x^2 + x*y + y^2 - (a+b+c)*(x+y) + (a*b+a*c+b*c)) = 0 by
    linarith only [hx, hy])).resolve_left (sub_ne_zero.mpr h.ne)

private theorem coefficients {a b c x y z t : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : (x-a)*(x-b)*(x-c) = t) (hy : (y-a)*(y-b)*(y-c) = t)
    (hz : (z-a)*(z-b)*(z-c) = t) :
    x+y+z = a+b+c ∧ x*y+x*z+y*z = a*b+a*c+b*c ∧ x*y*z = a*b*c + t := by
  have h₁ := divided_difference hxy hx hy
  have h₂ := divided_difference hyz hy hz
  have h₃ : (x-z) * (x+y+z - (a+b+c)) = 0 := by linarith only [h₁,h₂]
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
    (sub_ne_zero.mpr (hxy.trans hyz).ne))
  have hp : x*y+x*z+y*z = a*b+a*c+b*c := by
    have h := congrArg (fun r : ℝ => r*(x+y)) hs
    linarith only [h₁,h]
  refine ⟨hs, hp, ?_⟩
  have h₄ := congrArg (fun r : ℝ => r*x^2) hs
  have h₅ := congrArg (fun r : ℝ => r*x) hp
  linarith only [hx,h₄,h₅]

/-- Every sufficiently small perturbation of the product is realized
while the first two elementary symmetric functions are held fixed. -/
theorem neighborhood {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ x+y+z = a+b+c ∧
    x*y+x*z+y*z = a*b+a*c+b*c ∧ x*y*z = a*b*c + t := by
  let f : ℝ → ℝ := fun x => (x-a)*(x-b)*(x-c)
  have hf : Continuous f :=
    ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).mul
      (continuous_id.sub continuous_const)
  obtain ⟨p, hap, hpb⟩ := exists_between hab
  obtain ⟨q, hbq, hqc⟩ := exists_between hbc
  let r := c + 1
  have hcr : c < r := by dsimp [r]; linarith
  have h₀ : f 0 < 0 := mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr (ha.trans hab)))
    (sub_neg.mpr ((ha.trans hab).trans hbc))
  have h₁ : 0 < f p := mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (sub_pos.mpr hap) (sub_neg.mpr hpb))
    (sub_neg.mpr (hpb.trans hbc))
  have h₂ : f q < 0 := mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (hab.trans hbq)) (sub_pos.mpr hbq)) (sub_neg.mpr hqc)
  have h₃ : 0 < f r := mul_pos
    (mul_pos (sub_pos.mpr ((hab.trans hbc).trans hcr)) (sub_pos.mpr (hbc.trans hcr)))
    (sub_pos.mpr hcr)
  refine ⟨min (min (-f 0) (f p)) (min (-f q) (f r)),
    lt_min (lt_min (neg_pos.mpr h₀) h₁) (lt_min (neg_pos.mpr h₂) h₃), ?_⟩
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht
  obtain ⟨ht₀, htp⟩ := lt_min_iff.mp ht₁
  obtain ⟨htq, htr⟩ := lt_min_iff.mp ht₂
  have h₀t : f 0 < t := by linarith only [(abs_lt.mp ht₀).1]
  have hqt : f q < t := by linarith only [(abs_lt.mp htq).1]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (ha.trans hap).le
    hf.continuousOn (show t ∈ Set.Ioo (f 0) (f p) from ⟨h₀t,(abs_lt.mp htp).2⟩)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' (hpb.trans hbq).le
    hf.continuousOn (show t ∈ Set.Ioo (f q) (f p) from ⟨hqt,(abs_lt.mp htp).2⟩)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo (hqc.trans hcr).le
    hf.continuousOn (show t ∈ Set.Ioo (f q) (f r) from ⟨hqt,(abs_lt.mp htr).2⟩)
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  exact ⟨x,y,z,hx.1,hxy,hyz,coefficients (a:=a) (b:=b) (c:=c) (t:=t)
    hxy hyz hfx hfy hfz⟩

theorem exists_perturbation {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ l m n u v w : ℝ, 0 < l ∧ 0 < m ∧ 0 < n ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    l+m+n=a+b+c ∧ l*m+l*n+m*n=a*b+a*c+b*c ∧
    u+v+w=a+b+c ∧ u*v+u*w+v*w=a*b+a*c+b*c ∧
    l*m*n + u*v*w = 2*(a*b*c) ∧ l*m*n ≠ u*v*w := by
  obtain ⟨ε, hε, H⟩ := neighborhood ha hab hbc
  obtain ⟨t, ht, htε⟩ := exists_between hε
  obtain ⟨l,m,n,hl,hlm,hmn,hs,hp,hq⟩ := H t (by rwa [abs_of_pos ht])
  obtain ⟨u,v,w,hu,huv,hvw,hs',hp',hq'⟩ := H (-t) (by rwa [abs_neg, abs_of_pos ht])
  exact ⟨l,m,n,u,v,w,hl,hl.trans hlm,(hl.trans hlm).trans hmn,
    hu,hu.trans huv,(hu.trans huv).trans hvw,hs,hp,hs',hp',
    by linarith only [hq,hq'], by intro he; linarith only [hq,hq',ht,he]⟩

end FiveQubit.Triple
