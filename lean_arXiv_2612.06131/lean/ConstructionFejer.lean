module
public import ConstructionQuadrature
public import Construction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace QECC.Construction
open Finset Real Polynomial Polynomial.Chebyshev
open scoped Polynomial

/-- The base Fejér weights in the supplement, indexed from zero. -/
noncomputable def weight (N M v : ℕ) : ℝ :=
  (1 - 2 * ∑ j ∈ range N, cos ((2*(j+1) : ℕ) * nodeAngle M v) /
      (4 * ((j : ℝ) + 1)^2 - 1)) / (M : ℝ)

private theorem cosine_inner {M p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpm : p < M) (hqm : q < M) :
    ∑ v ∈ range M, cos (p * nodeAngle M v) * cos (q * nodeAngle M v) =
      if p = q then (M : ℝ)/2 else 0 := by
  rcases lt_trichotomy p q with h | rfl | h
  · rw [ite_eq_right h.ne]; exact midpoint_cos_orthogonal h hqm
  · simp only [ite_true, ← sq]; exact midpoint_cos_square hp hpm
  · rw [ite_eq_right h.ne']; simpa [mul_comm] using midpoint_cos_orthogonal h hpm

private theorem discrete_mode {N M q : ℕ} (hn : M = 2*N+1) (hq : 0 < q) (hqm : q < M) :
    (∑ v ∈ range M, weight N M v * cos (q * nodeAngle M v)) =
     -∑ j ∈ range N, if 2*(j+1) = q then (1 : ℝ) / (4*((j:ℝ)+1)^2-1) else 0 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  let c (i v : ℕ) := cos (i * nodeAngle M v)
  let d (j : ℕ) := 4*((j:ℝ)+1)^2-1
  have step (v : ℕ) : weight N M v * c q v =
      (c q v - 2 * ∑ j ∈ range N, (c (2*(j+1)) v * c q v) / d j) / M := by
    dsimp [weight, c, d]
    rw [div_mul_eq_mul_div, sub_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 3
    apply sum_congr rfl
    intro j _
    ring
  change (∑ v ∈ range M, weight N M v * c q v) = _
  simp_rw [step]
  rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_comm]
  have h0 : ∑ v ∈ range M, c q v = 0 := midpoint_cos_sum hq (by omega)
  rw [h0, zero_sub]
  have hi (j : ℕ) (hj : j ∈ range N) :
      (∑ v ∈ range M, (c (2*(j+1)) v * c q v) / d j) =
      ((M : ℝ)/2) * (if 2*(j+1)=q then 1 / d j else 0) := by
    have hj' := mem_range.mp hj
    rw [← sum_div, cosine_inner (by omega) hq (by omega) hqm]
    split <;> ring
  rw [sum_congr rfl hi, ← mul_sum]
  dsimp [d]
  field_simp

private noncomputable def intU (n : ℕ) : ℝ :=
  ∫ x in (-1)..1, (U ℝ n).eval x

private theorem intU_formula (n : ℕ) : ((n : ℝ)+1) * intU n = 1 - (-1:ℝ)^(n+1) := by
  let p := T ℝ ((n : ℤ)+1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
    (fun x _ ↦ p.hasDerivAt x) (p.derivative.continuous.intervalIntegrable _ _)
  rw [show p.eval 1 = 1 from T_eval_one ..,
      show p.eval (-1) = ((n : ℤ)+1).negOnePow from T_eval_neg_one ..] at h
  have hder (x : ℝ) : p.derivative.eval x = ((n:ℝ)+1) * (U ℝ n).eval x := by
    simp [p, T_derivative_eq_U]
  simp_rw [hder] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [show (n : ℤ)+1 = ((n+1 : ℕ):ℤ) by simp, Int.cast_negOnePow_natCast] at h
  exact h

private noncomputable def meanT (q : ℕ) : ℝ :=
  (∫ x in (-1)..1, (T ℝ q).eval x) / 2

private theorem meanT_step (n : ℕ) : 4 * meanT (n+2) = intU (n+2) - intU n := by
  have h (x : ℝ) : 2 * (T ℝ (n+2 : ℕ)).eval x =
      (U ℝ (n+2 : ℕ)).eval x - (U ℝ n).eval x := by
    simpa using congrArg (fun p : ℝ[X] ↦ p.eval x) (two_mul_T_eq_U_sub_U ℝ (n : ℤ))
  have heq := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
    (a := (-1:ℝ)) (b := 1) (fun x _ ↦ h x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((U ℝ _).continuous.intervalIntegrable _ _)
    ((U ℝ _).continuous.intervalIntegrable _ _)] at heq
  dsimp [intU, meanT]
  push_cast at heq
  linarith

private theorem meanT_odd (j : ℕ) : meanT (2*j+1) = 0 := by
  cases j with
  | zero =>
    norm_num [meanT]
  | succ j =>
    have h1 := intU_formula (2*j+1)
    have h2 := intU_formula (2*j+1+2)
    have h := meanT_step (2*j+1)
    have aux (k : ℕ) : (2*(k:ℝ)+1+1) ≠ 0 := by positivity
    have h1z : intU (2*j+1) = 0 := by
      have hp : (-1:ℝ)^(2*j+1+1) = 1 := by rw [pow_add, pow_add, pow_mul]; norm_num
      rw [hp, sub_self, mul_eq_zero] at h1
      exact h1.resolve_left (by positivity)
    have h2z : intU (2*j+1+2) = 0 := by
      have hp : (-1:ℝ)^(2*j+1+2+1) = 1 := by rw [pow_add, pow_add, pow_add, pow_mul]; norm_num
      rw [hp, sub_self, mul_eq_zero] at h2
      exact h2.resolve_left (by positivity)
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    linarith

private theorem meanT_even (j : ℕ) :
    meanT (2*(j+1)) = -1 / (4*((j:ℝ)+1)^2-1) := by
  have intEven (k : ℕ) : intU (2*k) = 2 / (2*(k:ℝ)+1) := by
    apply (eq_div_iff (by positivity)).2
    have h := intU_formula (2*k)
    rw [pow_succ, pow_mul] at h
    norm_num at h
    linarith
  have h := meanT_step (2*j)
  have he : 2*j+2 = 2*(j+1) := by omega
  rw [he, intEven, intEven] at h
  have h1 : 2*(j:ℝ)+1 ≠ 0 := by positivity
  have h2 : 2*((j:ℝ)+1)+1 ≠ 0 := by positivity
  have hden : 4*((j:ℝ)+1)^2-1 ≠ 0 := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    nlinarith [sq_nonneg (j:ℝ)]
  push_cast at h
  field_simp at h ⊢
  nlinarith

private theorem cosine_exact {M N q : ℕ} (hn : M = 2*N+1) (hq : q < M) :
    ∑ v ∈ range M, weight N M v * (T ℝ q).eval (cos (nodeAngle M v)) = meanT q := by
  by_cases h0 : q = 0
  · subst q
    simpa [weight, meanT] using midpoint_weights_sum (N := N) (M := M) (by omega)
  simp_rw [T_real_cos, Int.cast_natCast]
  rw [discrete_mode hn (by omega) hq]
  obtain ⟨j, he | ho⟩ := Nat.even_or_odd' q
  · cases j with
    | zero => omega
    | succ j =>
      subst q
      rw [meanT_even]
      have iff_eq (i : ℕ) : 2*(i+1)=2*(j+1) ↔ i=j := by omega
      simp only [iff_eq]
      rw [Finset.sum_ite_eq' _ j, ite_eq_left (mem_range.mpr (by omega))]
      ring
  · subst q
    rw [meanT_odd]
    have hz (i : ℕ) : 2*(i+1) ≠ 2*j+1 := by omega
    simp [hz]

/-- Exact integration against uniform measure on [-1,1] with the displayed
Fejér weights for all real polynomials of degree below the odd node count M. -/
theorem fejer_exact_symmetric {N M : ℕ} (hn : M = 2*N+1)
    (p : ℝ[X]) (hp : p.natDegree < M) :
    (∑ v ∈ range M, weight N M v * p.eval (cos (nodeAngle M v))) =
      (∫ x in (-1)..1, p.eval x) / 2 := by
  have hmem : p ∈ degreeLT ℝ M := (mem_degreeLT ..).mpr
    ((degree_le_natDegree (p := p)).trans_lt (by exact_mod_cast hp))
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio M = Finset.range M by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  simp_rw [eval_finsetSum, eval_smul, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x ↦ c i * (chebyshevTsequence ℝ i).eval x) (fun i _ ↦
      (continuous_const.mul ((chebyshevTsequence ℝ i).continuous)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [chebyshevTsequence]
  have h := congrArg (fun t ↦ c i * t) (cosine_exact hn (mem_range.mp hi))
  dsimp [meanT] at h
  rw [Finset.mul_sum] at h
  convert h using 1
  · apply sum_congr rfl; intro v _; ring
  · ring

/-- Exactness on [0,1] for the actual nodes in the manuscript. -/
theorem fejer_exact {N M : ℕ} (hn : M = 2*N+1) (p : ℝ[X]) (hp : p.natDegree < M) :
    ∑ v ∈ range M, weight N M v * p.eval ((1+cos (nodeAngle M v))/2) =
      ∫ x in (0:ℝ)..1, p.eval x := by
  let affine : ℝ[X] := C (1/2) * X + C (1/2)
  have hd : affine.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_le ..).trans (by simp)
    · simp
  have hcomp : (p.comp affine).natDegree < M :=
    (natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simp))).trans_lt hp
  have h := fejer_exact_symmetric hn (p.comp affine) hcomp
  have hev (x : ℝ) : (p.comp affine).eval x = p.eval ((1/2)*x + 1/2) := by
    simp [affine]
  simp_rw [hev] at h
  rw [intervalIntegral.integral_comp_mul_add (fun x ↦ p.eval x)
    (by norm_num : (1/2:ℝ) ≠ 0) (1/2)] at h
  norm_num at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  congr 2
  ring

/-- Multiplication by the polynomial beta density gives the exact weighted rule
for each rotation parameter, provided the total degree is below M. -/
theorem beta_fejer_exact {N M : ℕ} (hn : M = 2*N+1) (p : ℝ[X]) (d : ℕ)
    (hp : p.natDegree + d < M) :
    (∑ v ∈ range M, let z := (1 + cos (nodeAngle M v))/2
      ((d:ℝ)+1) * (1-z)^d * weight N M v * p.eval z) =
      ∫ z in (0:ℝ)..1, ((d:ℝ)+1) * (1-z)^d * p.eval z := by
  let q : ℝ[X] := C ((d:ℝ)+1) * (1-X)^d * p
  have hlin : (1-(X:ℝ[X])).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have hpow : ((1-(X:ℝ[X]))^d).natDegree ≤ d := (natDegree_pow_le (p := (1-(X:ℝ[X]))) (n := d)).trans
    ((Nat.mul_le_mul_left _ hlin).trans (by simp))
  have hq : q.natDegree < M := by
    apply (natDegree_mul_le ..).trans_lt
    have hpol : (C ((d:ℝ)+1) * (1-X : ℝ[X])^d).natDegree ≤ d :=
      (natDegree_mul_le ..).trans (by simpa using hpow)
    omega
  have h := fejer_exact hn q hq
  have hev (z : ℝ) : q.eval z = ((d:ℝ)+1) * (1-z)^d * p.eval z := by simp [q]
  simp_rw [hev] at h
  rw [← h]
  apply sum_congr rfl
  intro v _
  dsimp
  ring

/-- Normalization for the actual beta-reweighted list, with no assumption on
the moments of a separate continuous probability measure. -/
theorem beta_weights_sum {N M : ℕ} (hn : M = 2*N+1) (d : ℕ) (hd : d < M) :
    (∑ v ∈ range M, let z := (1 + cos (nodeAngle M v))/2
      ((d:ℝ)+1) * (1-z)^d * weight N M v) = 1 := by
  have h := beta_fejer_exact hn (1:ℝ[X]) d (by simpa using hd)
  have hi : (∫ z in (0:ℝ)..1, ((d:ℝ)+1) * (1-z)^d) = 1 := by
    have deriv (z : ℝ) : HasDerivAt (fun t : ℝ ↦ -(1-t)^(d+1)) (((d:ℝ)+1)*(1-z)^d) z := by
      have hb : HasDerivAt (fun t : ℝ ↦ 1-t) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
      have hpow := (hb.pow (d+1)).neg
      change HasDerivAt (fun t : ℝ ↦ -(1-t)^(d+1)) _ z at hpow
      convert hpow using 1
      simp
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun z _ ↦ deriv z) ((continuous_const.mul ((continuous_const.sub continuous_id).pow d)).intervalIntegrable _ _)
    simpa using hft
  simpa [hi] using h

theorem beta_weight_pos {N M v : ℕ} (hn : M = 2*N+1) (hv : v < M) (d : ℕ) :
    let z := (1 + cos (nodeAngle M v))/2
    0 < ((d:ℝ)+1) * (1-z)^d * weight N M v := by
  have hm : 0 < M := by omega
  have hmr : (0 : ℝ) < M := by exact_mod_cast hm
  have hv' : (v:ℝ)+1 ≤ M := by exact_mod_cast hv
  have hangle : 0 < nodeAngle M v := by rw [nodeAngle_eq]; positivity
  have hangle' : nodeAngle M v < π := by
    rw [nodeAngle_eq]
    apply (div_lt_iff₀ hmr).2
    nlinarith [mul_le_mul_of_nonneg_right hv' pi_pos.le, pi_pos]
  have hcos : cos (nodeAngle M v) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0) hangle'.le hangle
  have hnode : 0 < 1 - (1+cos (nodeAngle M v))/2 := by linarith
  have hw : 0 < weight N M v := by
    simpa [weight, Nat.cast_mul, Nat.cast_add] using fejer_weight_pos N M hm (nodeAngle M v)
  dsimp only
  positivity

end QECC.Construction
