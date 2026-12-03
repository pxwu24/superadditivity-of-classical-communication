module
public import ColumnLawRecursion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory MeasureTheory.Measure Real Finset
open scoped ENNReal

def mass {I : Type*} [Fintype I] (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2
def normalize {I : Type*} [Fintype I] (x : I → ℂ) (i : I) := x i / (√(mass x) : ℂ)

@[fun_prop] theorem mass_meas {I : Type*} [Fintype I] : Measurable (@mass I _) := by
  unfold mass; fun_prop
@[fun_prop] theorem normalize_meas {I : Type*} [Fintype I] : Measurable (@normalize I _) := by
  unfold normalize; fun_prop

theorem gamma_positive_ae (n : ℕ) : ∀ᵐ t ∂gammaRadius n, 0 < t := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioi

theorem beta_interval_ae (n : ℕ) : ∀ᵐ z ∂betaFraction n, z ∈ Ioo (0:ℝ) 1 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioo

theorem cis_norm (θ : ℝ) : ‖cis θ‖ = 1 := by
  have h := Complex.norm_polarCoord_symm (1,θ)
  simpa [Complex.polarCoord_symm_apply, cis] using h

theorem mass_scale {n : ℕ} (t : ℝ) (u : Fin n → ℂ) (ht : 0 ≤ t) :
    mass (scale (t,u)) = t * mass u := by
  simp [mass,scale,mul_pow, Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t),Real.sq_sqrt ht]

theorem mass_next {n : ℕ} (z θ : ℝ) (u : Fin n → ℂ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hu : mass u = 1) :
    mass (nextColumn (z,θ,u)) = 1 := by
  rw [show mass (nextColumn (z,θ,u)) = ‖fromRadiusPhase (z,θ)‖^2 + mass (scale (1-z,u)) by
    simp [mass, nextColumn, prepend, Fin.sum_univ_succ]]
  simp [mass_scale _ _ (sub_nonneg.mpr hz'),hu,fromRadiusPhase,Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg z),Real.sq_sqrt hz,cis_norm]

theorem unit_column_ae (n : ℕ) : ∀ᵐ u ∂column n, mass u = 1 := by
  have hm {m : ℕ} : MeasurableSet {x : Fin m → ℂ | mass x = 1} := measurableSet_eq_fun mass_meas measurable_const
  induction n with
  | zero =>
    rw [column, ae_map_iff measurable_onePhase.aemeasurable hm]
    exact Filter.Eventually.of_forall fun θ ↦ by simp [mass,onePhase,singleton,cis_norm]
  | succ n ih =>
    rw [column, ae_map_iff measurable_nextColumn.aemeasurable hm]
    filter_upwards [quasiMeasurePreserving_fst.ae (beta_interval_ae n),
      quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae ih)] with p hz hu
    exact mass_next _ _ _ hz.1.le hz.2.le hu

/-- The complete stick-breaking/phase construction has the law of the
normalized vector of independent complex Gaussians, in every positive dimension. -/
theorem normalized_iid_law (n : ℕ) :
    (Measure.pi fun _ : Fin (n+1) ↦ gauss).map normalize = column n := by
  have h := reconstruct_gaussian n
  rw [← h.map_eq, Measure.map_map normalize_meas measurable_scale]
  have ae : normalize ∘ (@scale (n+1)) =ᵐ[(gammaRadius n).prod (column n)] Prod.snd := by
    filter_upwards [quasiMeasurePreserving_fst.ae (gamma_positive_ae n),
      quasiMeasurePreserving_snd.ae (unit_column_ae n)] with p ht hu
    ext i
    simp [normalize, mass_scale _ _ ht.le, hu, scale, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne',
      mul_div_cancel_left₀]
  rw [Measure.map_congr ae]
  exact Measure.snd_prod

end QECC.ColumnLaw
