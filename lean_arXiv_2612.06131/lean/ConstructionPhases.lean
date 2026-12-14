module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

public section
namespace QECC.Construction
open Complex Finset Real

/-- Uniform averaging of the Mth roots exactly reproduces continuous phase
averaging on every nonzero Fourier mode with |q| < M. -/
theorem phase_mode_vanishes {M : ℕ} {q : ℤ} (hq : q ≠ 0) (hdegree : q.natAbs < M) :
    (∑ v ∈ range M, ((Complex.exp (2*π*I / M)) ^ v) ^ q) = 0 ∧
    (∫ θ in (0:ℝ)..2*π, Complex.exp ((q:ℂ)*I*θ)) = 0 := by
  have hm : M ≠ 0 := by omega
  let root := Complex.exp (2*π*I / M)
  have hr : IsPrimitiveRoot root M := Complex.isPrimitiveRoot_exp M hm
  have hunit : root ^ q ≠ 1 := by
    intro he
    have hdvd := (hr.zpow_eq_one_iff_dvd q).mp he
    exact hq (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hdegree))
  have hM : (root ^ q)^M = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hr.zpow_eq_one, one_zpow]
  constructor
  · have hgeom := geom_sum_mul (root ^ q) M
    rw [hM, sub_self] at hgeom
    have hs := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hunit)
    convert hs using 1
    apply sum_congr rfl
    intro v _
    change (root ^ v)^q = (root^q)^v
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (v:ℤ) q]
  · have hqi : (q:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hq) Complex.I_ne_zero
    rw [integral_exp_mul_complex hqi]
    push_cast
    rw [show (q:ℂ)*I*(2*π) = q*(2*π*I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Exact normalized averages of a finite trigonometric polynomial, allowing
both positive and negative powers and an arbitrary complex constant term. -/
theorem phase_exact {M : ℕ} (hM : 0 < M) (modes : Finset ℤ) (coeff : ℤ → ℂ)
    (hd : ∀ q ∈ modes, q.natAbs < M) :
    (∑ v ∈ range M, ∑ q ∈ modes, coeff q * ((Complex.exp (2*π*I / M))^v)^q) / M =
    (∫ θ in (0:ℝ)..2*π, ∑ q ∈ modes, coeff q * Complex.exp ((q:ℂ)*I*θ)) / (2*π) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [sum_comm, sum_div, intervalIntegral.integral_finsetSum (f := fun q (θ : ℝ) ↦
    coeff q * Complex.exp ((q:ℂ)*I*θ)) (fun q _ ↦ (by fun_prop :
      Continuous (fun θ : ℝ ↦ coeff q * Complex.exp ((q:ℂ)*I*θ))).intervalIntegrable _ _),
    sum_div]
  apply sum_congr rfl
  intro q hq
  rw [← mul_sum, intervalIntegral.integral_const_mul]
  by_cases hzero : q = 0
  · subst q
    simp [hm, Real.pi_ne_zero, real_smul]
  · have he := phase_mode_vanishes hzero (hd q hq)
    rw [he.1, he.2]
    simp

end QECC.Construction
