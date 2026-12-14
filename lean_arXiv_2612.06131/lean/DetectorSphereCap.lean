import DetectorGaussian
import DetectorCapLaw

open Set MeasureTheory Measure Metric WithLp Finset Real
open scoped ENNReal Real BigOperators
noncomputable section
namespace QECDetector
variable {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin (n+1))
local notation "S" => sphere (0:V) 1

def projectionCap (i : Fin (n+1)) : Set S := {x | 2/3 < ‖x.val i‖^2}

theorem projectionCap_measurable (i : Fin (n+1)) : MeasurableSet (projectionCap i) := by
  unfold projectionCap
  apply measurableSet_lt measurable_const
  fun_prop

/-- The spherical cap at each coordinate eigenvector has its exact stated mass. -/
theorem projectionCap_probability (i : Fin (n+1)) :
    (sphereLaw V).real (projectionCap i) = ((3:ℝ)⁻¹)^n := by
  classical
  let f := (projectionCap i).indicator (fun _ => (1:ℝ))
  have prob : (∫ u, f u ∂sphereLaw V) = (sphereLaw V).real (projectionCap i) := by
    simp [f, integral_indicator_const _ (projectionCap_measurable i)]
  rw [← prob, ← gaussian_angular_coordinates (LinearIsometryEquiv.refl ℂ V) f]
  have one (z : Fin (n+1) → ℂ) : directionalLift f (toLp 2 z) =
        if 2 * (∑ j : Fin n, ‖z (i.succAbove j)‖^2) < ‖z i‖^2 then 1 else 0 := by
    by_cases hz : toLp 2 z = 0
    · have hzero : z = 0 := congrArg ofLp hz
      subst z; simp [directionalLift]
    have hn : 0 < ‖toLp 2 z‖ := norm_pos_iff.mpr hz
    have hs : ‖toLp 2 z‖^2 = ‖z i‖^2 + ∑ j : Fin n, ‖z (i.succAbove j)‖^2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
    let v := (homeomorphUnitSphereProd V ⟨toLp 2 z,hz⟩).1
    have hv : ‖v.val i‖^2 = ‖z i‖^2 / ‖toLp 2 z‖^2 := by
      simp [v, homeomorphUnitSphereProd_apply_fst_coe, norm_smul, sq_abs, mul_pow, div_eq_inv_mul]
    have hiff : v ∈ projectionCap i ↔ 2 * (∑ j : Fin n, ‖z (i.succAbove j)‖^2) < ‖z i‖^2 := by
      change 2/3 < ‖v.val i‖^2 ↔ _
      rw [hv, lt_div_iff₀ (sq_pos_of_pos hn), hs]
      constructor <;> intro e <;> linarith
    simp only [directionalLift, dif_neg hz]
    change (if v ∈ projectionCap i then 1 else 0) = _
    rw [hiff]
  change (∫ z : Fin (n+1) → ℂ, directionalLift f (toLp 2 z) * _) = _
  simp only [one]
  exact gaussian_coordinate_cap i

end QECDetector
