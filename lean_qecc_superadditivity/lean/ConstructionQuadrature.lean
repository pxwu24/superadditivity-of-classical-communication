module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

namespace QECC.Construction

open Finset Real

/-- The angles of the midpoints for the Fejér quadrature rule on [0,1]. -/
@[expose] noncomputable def nodeAngle (M v : ℕ) : ℝ := ((v : ℝ) + 1/2) * π / M

theorem nodeAngle_eq (M v : ℕ) : nodeAngle M v = ((v : ℝ) + 1/2) * π / M := rfl

/-- Every nonzero frequency below twice the node count vanishes on averaging.
This is the finite Fourier identity underlying the parameter-list lemma. -/
theorem midpoint_cos_sum {M q : ℕ} (hq : 0 < q) (hqm : q < 2*M) :
    ∑ v ∈ range M, cos (q * nodeAngle M v) = 0 := by
  have hm : 0 < M := by omega
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hqm' : (q : ℝ) < 2 * M := by exact_mod_cast hqm
  let a : ℝ := q * π / M
  have ha : 0 < a/2 := by dsimp [a]; positivity
  have ha' : a/2 < π := by
    dsimp [a]
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (div_lt_iff₀ hm').2
    nlinarith [mul_lt_mul_of_pos_right hqm' pi_pos]
  have hs := Real.sin_mul_sum_cos M a (a/2)
  have hmA : (M : ℝ) * a = q * π := by dsimp [a]; field_simp
  have hh : ((M : ℝ) - 1) * a / 2 + a/2 = (M : ℝ) * a / 2 := by ring
  rw [hh, hmA] at hs
  have hz := Real.sin_two_mul (q * π / 2)
  rw [show 2 * ((q : ℝ) * π / 2) = q * π by ring, sin_nat_mul_pi] at hz
  have hz' : sin (q * π / 2) * cos (q * π / 2) = 0 := by linarith
  rw [hz'] at hs
  have hsum := (mul_eq_zero.mp hs).resolve_left (ne_of_gt (sin_pos_of_pos_of_lt_pi ha ha'))
  convert hsum using 1
  apply sum_congr rfl
  intro v _
  congr 1
  dsimp [a, nodeAngle]
  ring

/-- Off-diagonal part of the discrete cosine orthogonality relation. -/
theorem midpoint_cos_orthogonal {M p q : ℕ} (hpq : p < q) (hqm : q < M) :
    ∑ v ∈ range M, cos (p * nodeAngle M v) * cos (q * nodeAngle M v) = 0 := by
  have hplus := midpoint_cos_sum (q := q+p) (M := M) (by omega) (by omega)
  have hminus := midpoint_cos_sum (q := q-p) (M := M) (by omega) (by omega)
  have hpoint (v : ℕ) :
      2 * (cos (p * nodeAngle M v) * cos (q * nodeAngle M v)) =
        cos ((q+p : ℕ) * nodeAngle M v) + cos ((q-p : ℕ) * nodeAngle M v) := by
    rw [Nat.cast_add, Nat.cast_sub hpq.le, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  have h := Finset.sum_congr (s₁ := range M) rfl (fun v _ ↦ hpoint v)
  rw [← mul_sum, sum_add_distrib, hplus, hminus] at h
  linarith

/-- Positive-frequency diagonal in the same orthogonality relation. -/
theorem midpoint_cos_square {M q : ℕ} (hq : 0 < q) (hqm : q < M) :
    ∑ v ∈ range M, (cos (q * nodeAngle M v))^2 = M/2 := by
  have hdouble := midpoint_cos_sum (q := 2*q) (M := M) (by omega) (by omega)
  have hpoint (v : ℕ) : 2 * (cos (q * nodeAngle M v))^2 =
      1 + cos ((2*q : ℕ) * nodeAngle M v) := by
    push_cast
    rw [mul_assoc, Real.cos_two_mul]
    ring
  have h := Finset.sum_congr (s₁ := range M) rfl (fun v _ ↦ hpoint v)
  rw [← mul_sum, sum_add_distrib, hdouble] at h
  simp at h
  linarith

/-- The weights in Eq. (supp-alphabet), before multiplication by the beta
density, have total mass one. The manuscript uses N = (M-1)/2. -/
theorem midpoint_weights_sum {N M : ℕ} (hn : N < M) :
    ∑ v ∈ range M, (1 - 2 * ∑ j ∈ range N,
      cos ((2*(j+1) : ℕ) * nodeAngle M v) /
          (4 * ((j : ℝ) + 1)^2 - 1)) / (M : ℝ) = 1 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hz : (∑ j ∈ range N, ∑ v ∈ range M,
      cos ((2*(j+1) : ℕ) * nodeAngle M v) / (4 * ((j : ℝ) + 1)^2 - 1)) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← Finset.sum_div, midpoint_cos_sum (by omega) (by omega), zero_div]
  rw [hz]
  simp [hm]

end QECC.Construction
