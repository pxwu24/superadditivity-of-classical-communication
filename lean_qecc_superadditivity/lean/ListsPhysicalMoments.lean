import ColumnLawDirection
import ListsMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory Real QECC.Construction
open scoped ENNReal

/-- The angle convention used for the positive-radius polar chart gives
the uniform-circle expectation on every periodic observable. -/
theorem physical_phase_integral (f : ℝ → ℂ) (h : Function.Periodic f (2*π)) :
    (∫ θ, f θ ∂phase) = (∫ θ in (0:ℝ)..2*π, f θ)/(2*(π:ℂ)) := by
  have hp := h.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π=π by ring,zero_add] at hp
  rw [phase,integral_withDensity_eq_integral_toReal_smul measurable_const
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (by positivity), integral_smul,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),hp]
  simp [Complex.real_smul, div_eq_inv_mul]

/-- Direct bridge from the physical phase in the Givens circuit to the
same finite Fourier moments used in the exact lists. -/
theorem physical_phase_moment {M : ℕ} (hM : 0 < M) (q : ℤ) (hq : q.natAbs < M) :
    (∫ θ, (cis θ)^q ∂phase) = phaseNodeMoment M q := by
  have hcis : Function.Periodic cis (2*π) := fun θ ↦ by simp [cis, Real.cos_periodic θ, Real.sin_periodic θ]
  rw [physical_phase_integral _ (fun θ ↦ congrArg (·^q) (hcis θ)), phase_component hM q hq]
  unfold phaseIntervalMoment
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hc : cis θ = Complex.exp ((θ:ℂ)*Complex.I) := by simp [cis,Complex.exp_mul_I]
  change cis θ^q = Complex.exp ((q:ℂ)*Complex.I*θ)
  rw [hc, ← Complex.exp_int_mul]
  congr 1
  ring

theorem physical_phase_mixed {M : ℕ} (a b : ℕ) (hab : a+b<M) :
    (∫ θ, cis θ^a * (star (cis θ))^b ∂phase) = phaseNodeMoment M ((a:ℤ)-b) := by
  have h (θ : ℝ) : cis θ^a * (star (cis θ))^b = cis θ^((a:ℤ)-b) := by
    have hz : cis θ ≠ 0 := by intro he; simpa [he] using cis_norm θ
    change cis θ^a * ((starRingEnd ℂ) (cis θ))^b = _
    rw [← Complex.inv_eq_conj (cis_norm θ), zpow_sub₀ hz]
    simp [div_eq_mul_inv]
  simp_rw [h]
  exact physical_phase_moment (by omega) _ (by omega)

/-- The beta coordinate of the actual joint circuit measure integrates
against the stated interval polynomial density. -/
theorem physical_beta_integral (n : ℕ) (f : ℝ → ℝ) :
    (∫ z, f z ∂betaFraction n) = ∫ z in (0:ℝ)..1, ((n:ℝ)+1)*(1-z)^n * f z := by
  rw [betaFraction,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (betaDensity n) by unfold betaDensity; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with z hz
  have hp := sub_nonneg.mpr hz.2.le
  rw [betaDensity,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem physical_rotation_moment {N M : ℕ} (hM : M=2*N+1) (n a b D : ℕ)
    (hdeg : a+b≤D) (hbudget : D/2+n<M) :
    (∫ z, signMoment a b z ∂betaFraction n) = rotationNodeMoment N M n a b := by
  rw [physical_beta_integral, rotation_component hM n a b D hdeg hbudget]
  rfl

end QECC.ColumnLaw
