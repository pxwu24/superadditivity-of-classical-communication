module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith

public section
namespace QECC.Construction
open Set Metric MeasureTheory
open scoped Pointwise ENNReal

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A ball of radius 1/1001 in the ambient unit ball lies in the cone over
the cap of radius 1/500. This gives the paper's constant without a net. -/
theorem small_ball_in_cap_cone (x : E) (hx : ‖x‖=1) :
    ball (((1000:ℝ)/1001) • x) (1/1001) ⊆
      Ioo (0:ℝ) 1 • (ball x (1/500) ∩ sphere (0:E) 1) := by
  let c : ℝ := 1000/1001
  let r : ℝ := 1/1001
  have hc : 0 < c := by norm_num [c]
  have hcx : ‖c • x‖ = c := by simp [norm_smul, abs_of_pos hc, hx]
  intro y hy
  change dist y (c • x) < r at hy
  have hdiff : |c - ‖y‖| ≤ dist y (c • x) := by
    rw [dist_comm, dist_eq_norm]
    simpa only [hcx] using abs_norm_sub_norm_le (c • x) y
  have hn := abs_le.mp hdiff
  have hypos : 0 < ‖y‖ := by dsimp [c,r] at *; linarith [hn.2]
  have hylt : ‖y‖ < 1 := by dsimp [c,r] at *; linarith [hn.1]
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hypos.ne']
  have hus : ‖y‖ • u = y := by simp [u, smul_smul, hypos.ne']
  have hcuy : dist (c • u) y = |c - ‖y‖| := by
    calc dist (c • u) y = ‖c • u - ‖y‖ • u‖ := by rw [hus, dist_eq_norm]
         _ = _ := by rw [← sub_smul, norm_smul, hu]; simp
  have hscale : dist (c • u) (c • x) = c * dist u x := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have htri := dist_triangle (c • u) y (c • x)
  rw [hscale, hcuy] at htri
  have hcap : u ∈ ball x (1/500) := by
    rw [mem_ball]
    dsimp [c,r] at hy htri
    linarith
  exact ⟨‖y‖, ⟨hypos,hylt⟩, u, ⟨hcap, by simpa using hu⟩, hus⟩

/-- Relative measure of the cap for uniform spherical measure in any
finite-dimensional real normed space (in particular for the Hermitian sphere). -/
theorem haar_cap_probability [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : sphere (0:E) 1) :
    ENNReal.ofReal ((1/1001:ℝ)^(Module.finrank ℝ E)) * μ.toSphere univ ≤
      μ.toSphere (ball x (1/500)) := by
  have hx : ‖(x:E)‖ = 1 := by simp
  rw [μ.toSphere_apply_univ, μ.toSphere_apply' measurableSet_ball, Subtype.image_ball, ofPred_mem_eq]
  calc
    _ = (Module.finrank ℝ E : ℝ≥0∞) * μ (ball (((1000:ℝ)/1001) • (x:E)) (1/1001)) := by
      rw [μ.addHaar_ball_of_pos (((1000:ℝ)/1001) • (x:E)) (by norm_num : (0:ℝ) < 1/1001)]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (small_ball_in_cap_cone (x:E) hx)) (by positivity)

end
end QECC.Construction
