module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

@[expose] public section
namespace QECC.Construction
open Polynomial Real
open scoped Polynomial

/-- The polynomial remaining after averaging the two signs of a plane rotation
on the monomial c^a s^b. -/
noncomputable def rotationMoment (a b : ℕ) : ℝ[X] :=
  if a % 2 = 0 ∧ b % 2 = 0 then X^(a/2) * (1-X)^(b/2) else 0

private theorem sign_average (a : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ((√z)^a + (-√z)^a) / 2 = if a%2=0 then z^(a/2) else 0 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' a
  · simp [pow_mul, Real.sq_sqrt hz]
  · have ho : Odd (2*j+1) := ⟨j,rfl⟩
    rw [ho.neg_pow]
    simp

theorem four_sign_average (a b : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let c := √z
    let s := √(1-z)
    (c^a*s^b + c^a*(-s)^b + (-c)^a*s^b + (-c)^a*(-s)^b)/4 =
      (rotationMoment a b).eval z := by
  dsimp only
  rw [show ((√z)^a*(√(1-z))^b + (√z)^a*(-√(1-z))^b +
       (-√z)^a*(√(1-z))^b + (-√z)^a*(-√(1-z))^b)/4 =
       (((√z)^a + (-√z)^a)/2) * (((√(1-z))^b + (-√(1-z))^b)/2) by ring,
      sign_average a hz, sign_average b (sub_nonneg.mpr hz')]
  by_cases ha : a%2=0 <;> by_cases hb : b%2=0 <;> simp [rotationMoment, ha, hb]

theorem rotation_moment_degree (a b : ℕ) :
    (rotationMoment a b).natDegree ≤ (a+b)/2 := by
  unfold rotationMoment
  split
  · have hlin : (1-(X:ℝ[X])).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have h : ((1-(X:ℝ[X]))^(b/2)).natDegree ≤ b/2 := (natDegree_pow_le (p := (1-(X:ℝ[X]))) (n := b/2)).trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simp))
    apply (natDegree_mul_le ..).trans
    rw [natDegree_X_pow]
    omega
  · simp

end QECC.Construction
