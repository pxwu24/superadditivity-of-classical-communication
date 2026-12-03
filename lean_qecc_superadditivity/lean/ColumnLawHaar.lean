module
public import ColumnLawDirection
public import ColumnLawStandard
public import MeanOrbit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure Matrix WithLp
open scoped Matrix

private theorem mass_ofLp {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) :
    mass (ofLp v) = ‖v‖^2 := by simpa [mass] using (EuclideanSpace.norm_sq_eq v).symm

private theorem normalize_scaled {I : Type*} [Fintype I] (x w : EuclideanSpace ℂ I) (hx : ‖x‖=1)
    (hw : w ≠ 0) : normalize (ofLp (‖w‖ • x)) = ofLp x := by
  ext i
  rw [normalize, mass_ofLp, Real.sqrt_sq (norm_nonneg _),norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),hx, mul_one]
  change ((‖w‖ : ℂ) * x i) / (‖w‖ : ℂ) = x i
  rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "I" => ι
local notation "V" => EuclideanSpace ℂ I
local notation "G" => unitary (Matrix I I ℂ)

/-- The beta/phase column law is the Haar orbit law of every fixed unit
vector. Applied to the first coordinate vector, this gives the exact
first-column marginal needed by the recursive Haar theorem. -/
theorem normalized_iid_eq_orbit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : V) (hx : ‖x‖=1) :
    (Measure.pi fun _ : I ↦ gauss).map normalize = μ.map (fun U : G ↦ ofLp (QECMean.matrixAction U x)) := by
  let γ := QECMean.standardLaw I
  let O (U : G) := ofLp (QECMean.matrixAction U x)
  let f (p : V × G) := ‖p.1‖ • QECMean.matrixAction p.2 x
  have he : Measurable (ofLp : V → (I → ℂ)) := (standard_coordinates I).measurable
  have ho : Measurable O := he.comp ((QECMean.continuous_matrixAct (fun u : G ↦ u)
    (fun _ ↦ x) continuous_id continuous_const).measurable)
  have hf : Measurable f := by
    have h := QECMean.continuous_matrixAct (fun p : V × G ↦ p.2) (fun _ ↦ x) continuous_snd continuous_const
    exact (continuous_fst.norm.smul h).measurable
  have polar : (γ.prod μ).map f = γ := (QECMean.polar_gaussian_law μ x hx).map_eq
  have hn : ∀ᵐ w ∂γ, w ≠ 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact (QECMean.cartesianVolume I).ae_ne 0
  have hae : ((normalize ∘ ofLp) ∘ f) =ᵐ[γ.prod μ] O ∘ Prod.snd := by
    filter_upwards [quasiMeasurePreserving_fst.ae hn] with p hp
    exact normalize_scaled _ _ (by simp [hx]) hp
  rw [← (standard_coordinates I).map_eq, Measure.map_map normalize_meas he]
  change γ.map (normalize ∘ ofLp) = μ.map O
  conv_lhs => rw [← polar, Measure.map_map (normalize_meas.comp he) hf, Measure.map_congr hae]
  rw [← Measure.map_map ho measurable_snd]
  exact congrArg (Measure.map O) Measure.snd_prod

theorem stick_breaking_haar_column {n : ℕ}
    [MeasurableSpace (unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))]
    [BorelSpace (unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))]
    [SecondCountableTopology (unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))]
    [MeasurableMul (unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))]
    (μ : Measure (unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : EuclideanSpace ℂ (Fin (n+1))) (hx : ‖x‖ = 1) :
    column n = μ.map (fun U ↦ ofLp (QECMean.matrixAction U x)) :=
  (normalized_iid_law n).symm.trans (normalized_iid_eq_orbit μ x hx)

end QECC.ColumnLaw
