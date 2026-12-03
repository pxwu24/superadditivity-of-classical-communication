import DetectorRandom
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory Set
noncomputable section
namespace QECDetector

/-- The complement of the measurable hull of the failure set. This canonical
measurable event is contained pointwise in success, for every sample. -/
def thresholdEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ) :=
  (toMeasurable μ {x : Ω | ¬ H x < 1})ᶜ

theorem threshold_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ) :
    MeasurableSet (thresholdEvent μ H) := (measurableSet_toMeasurable ..).compl

theorem threshold_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ)
    {x : Ω} (h : x ∈ thresholdEvent μ H) : H x < 1 := by
  by_contra hb
  exact h (subset_toMeasurable μ _ hb)

theorem threshold_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → ℝ)
    [IsProbabilityMeasure μ] (hi : Integrable H μ) (hnon : ∀ x, 0 ≤ H x) {ε : ℝ}
    (hm : (∫ x, H x ∂μ) < ε) : 1-ε < μ.real (thresholdEvent μ H) := by
  have hs : NullMeasurableSet {x | H x < 1} μ := nullMeasurableSet_lt hi.aemeasurable aemeasurable_const
  have he : thresholdEvent μ H =ᵐ[μ] {x | H x < 1} := by
    have hh := hs.compl.toMeasurable_ae_eq
    filter_upwards [hh] with x hx
    apply propext
    change (¬ x ∈ toMeasurable μ ({y | H y < 1}ᶜ)) ↔ H x < 1
    change (x ∈ toMeasurable μ _) = (¬ H x < 1) at hx
    rw [hx]
    exact not_not
  rw [Measure.real, measure_congr he]
  exact markov_success μ H _ hi hnon (fun _ h => h) hm
end QECDetector
