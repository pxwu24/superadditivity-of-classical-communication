module
public import ConstructionSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
namespace QECMean
open Finset Real
/-- The determinant in the Gaussian moment bound is uniformly controlled
even when the normalized radius comparison scales every eigenvalue. -/
theorem scaled_determinant {I : Type*} [Fintype I] (v : I→ℝ)
    (htr : ∑ i,v i=0) (hsq : ∑ i,(v i)^2=1) (r : ℝ) (hr : |r|≤1) :
    (∀ i, ((2/9:ℝ)*r)*v i < 1) ∧
    ∏ i,(1-((2/9:ℝ)*r)*v i)⁻¹ ≤ exp (-log (1-2/9)-2/9) := by
  let e := fun i ↦ r*v i
  have h₁ : ∑ i,e i=0 := by simp [e, ← Finset.mul_sum,htr]
  have h₂ : ∑ i,(e i)^2≤1 := by
    simp only [e,mul_pow,← Finset.mul_sum,hsq,mul_one]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hb (i : I) : (2/9:ℝ)*e i<1 := by
    have hi : (e i)^2≤1 := (single_le_sum (fun j _ ↦ sq_nonneg (e j)) (mem_univ i)).trans h₂
    nlinarith [sq_nonneg (e i-1)]
  have hd := QECC.Construction.traceless_logdet_bound e (by norm_num : (0:ℝ)≤2/9) (by norm_num) h₁ h₂
  have hh := exp_le_exp.mpr hd
  simp only [Real.exp_sum, Real.exp_neg, fun i ↦ Real.exp_log (sub_pos.mpr (hb i))] at hh
  exact ⟨fun i ↦ by simpa only [mul_assoc,e] using hb i, by simpa only [mul_assoc,e] using hh⟩
end QECMean