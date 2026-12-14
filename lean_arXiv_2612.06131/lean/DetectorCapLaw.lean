import ConstructionGaussianCap
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Measure Metric Set Finset WithLp Real
open scoped ENNReal BigOperators
noncomputable section
namespace QECDetector

private def density (z : ℂ) : ℝ := π⁻¹ * exp (-‖z‖^2)

/-- Cartesian Gaussian mass of a projection cap. The distinguished coordinate
may be any index and the dimension may be arbitrarily large. -/
theorem gaussian_coordinate_cap {n : ℕ} (i : Fin (n+1)) :
    (∫ z : Fin (n+1) → ℂ, (if 2 * (∑ j : Fin n, ‖z (i.succAbove j)‖^2) < ‖z i‖^2 then 1 else 0) *
      ∏ j, density (z j)) = ((3:ℝ)⁻¹)^n := by
  let Ω := ℂ × (Fin n → ℂ)
  let S : Set Ω := {p | 2 * (∑ j, ‖p.2 j‖^2) < ‖p.1‖^2}
  let pdf : Ω → ℝ := fun p => density p.1 * ∏ j, density (p.2 j)
  let f := S.indicator pdf
  let M := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) i
  have step (z : Fin (n+1) → ℂ) : f (M z) =
      (if 2 * (∑ j : Fin n, ‖z (i.succAbove j)‖^2) < ‖z i‖^2 then 1 else 0) * ∏ j, density (z j) := by
    change (if _ then _ else _) = _
    rw [Fin.prod_univ_succAbove (fun j => density (z j)) i]
    by_cases h : 2 * (∑ j : Fin n, ‖z (i.succAbove j)‖^2) < ‖z i‖^2 <;> simp [S, M, pdf, Fin.removeNth, h]
  have mass (d : ℕ) : (∫ z : Fin d → ℂ, ∏ j, density (z j)) = 1 := by
    simpa [density] using QECGaussian.diagonal_mgf (fun _ : Fin d => 0) 0 (fun _ => by norm_num)
  have i1 : Integrable density := by
    apply Integrable.of_integral_ne_zero
    simpa [density] using (show (∫ z : ℂ, exp (0*‖z‖^2) * (π⁻¹*exp (-‖z‖^2))) ≠ 0 by
      rw [QECGaussian.single_coordinate (by norm_num : (0:ℝ)<1)]; norm_num)
  have ip : Integrable (fun z : Fin n → ℂ => ∏ j, density (z j)) :=
    Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  have hi : Integrable f (volume.prod volume) :=
    (i1.mul_prod ip).indicator (show MeasurableSet S by dsimp [S]; measurability)
  simp_rw [← step]
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) i).integral_comp M.measurableEmbedding f]
  rw [show (volume : Measure Ω) = volume.prod volume from rfl, integral_prod_symm _ hi]
  have inn (y : Fin n → ℂ) : (∫ z : ℂ, f (z,y)) =
      (∫ z : ℂ, if √(2 * ∑ j, ‖y j‖^2) < ‖z‖ then density z else 0) * ∏ j, density (y j) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    have h : 0 ≤ 2 * ∑ j, ‖y j‖^2 := by positivity
    by_cases e : √(2 * ∑ j, ‖y j‖^2) < ‖z‖
    · have k := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).2 e
      rw [Real.sq_sqrt h] at k
      change (if 2 * ∑ j, ‖y j‖^2 < ‖z‖^2 then _ else _) = _
      rw [if_pos k, if_pos e]
    · have k : ¬2 * ∑ j, ‖y j‖^2 < ‖z‖^2 := by
        intro hh
        exact e ((sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 (by simpa only [Real.sq_sqrt h] using hh))
      change (if 2 * ∑ j, ‖y j‖^2 < ‖z‖^2 then _ else _) = _
      rw [if_neg k, if_neg e, zero_mul]
  simp_rw [inn]
  simpa [density] using QECC.Construction.gaussian_projection_cap (ι := Fin n)

end QECDetector

