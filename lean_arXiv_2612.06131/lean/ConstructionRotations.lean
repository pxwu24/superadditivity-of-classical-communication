module
public import ConstructionFejer
public import ConstructionSigns

@[expose] public section
namespace QECC.Construction

open Finset Real Polynomial

noncomputable def signMoment (a b : ℕ) (z : ℝ) : ℝ :=
  let c := √z
  let s := √(1-z)
  (c^a*s^b + c^a*(-s)^b + (-c)^a*s^b + (-c)^a*(-s)^b)/4

/-- The complete finite rotation alphabet matches the continuous beta
distribution and independent fair signs on an arbitrary polynomial in c and s,
written as a finite sum of monomials. -/
theorem rotation_list_exact {N M d D : ℕ} (hn : M = 2*N+1)
    (s : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → ℝ)
    (hdeg : ∀ e ∈ s, e.1+e.2 ≤ D) (hbudget : D/2+d < M) :
    (∑ v ∈ range M, let z := (1 + cos (nodeAngle M v))/2
      ((d:ℝ)+1) * (1-z)^d * weight N M v *
        ∑ e ∈ s, coeff e * signMoment e.1 e.2 z) =
    ∫ z in (0:ℝ)..1, ((d:ℝ)+1) * (1-z)^d *
        ∑ e ∈ s, coeff e * signMoment e.1 e.2 z := by
  let p : ℝ[X] := ∑ e ∈ s, C (coeff e) * rotationMoment e.1 e.2
  have hp : p.natDegree ≤ D/2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    apply (natDegree_mul_le ..).trans
    simp only [natDegree_C, zero_add]
    exact (rotation_moment_degree ..).trans (Nat.div_le_div_right (hdeg e he))
  have h := beta_fejer_exact hn p d (by omega)
  have ev (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
      p.eval z = ∑ e ∈ s, coeff e * signMoment e.1 e.2 z := by
    simp only [p, eval_finsetSum, eval_mul, eval_C]
    apply sum_congr rfl
    intro e _
    rw [← four_sign_average e.1 e.2 hz hz']
    rfl
  have evnode (v : ℕ) :
      p.eval ((1 + cos (nodeAngle M v))/2) = ∑ e ∈ s,
        coeff e * signMoment e.1 e.2 ((1 + cos (nodeAngle M v))/2) :=
    ev _ (by linarith [neg_one_le_cos (nodeAngle M v)]) (by linarith [cos_le_one (nodeAngle M v)])
  dsimp only at h ⊢
  simp_rw [evnode] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hz
  exact congrArg (fun y ↦ ((d:ℝ)+1) * (1-z)^d * y) (ev z hz.1 hz.2)

end QECC.Construction
