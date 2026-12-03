module
public import MeanOrbit
public import MeanJensen
public import MeanArray
public import MeanRadius
public import Radial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Finset Matrix WithLp Real
open scoped Matrix InnerProductSpace
noncomputable section
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)

theorem polar_row_law [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : V) (hx : ‖x‖=1) :
    HasLaw (fun p : (I → G) × (I → V) ↦ fun i ↦ ‖p.2 i‖ • matrixAction (p.1 i) x)
      (Measure.pi fun _ : I ↦ standardLaw D)
      ((Measure.pi fun _ : I ↦ μ).prod (Measure.pi fun _ : I ↦ standardLaw D)) := by
  have mp : MeasurePreserving (fun p : G×V ↦ ‖p.2‖ • matrixAction p.1 x)
    (μ.prod (standardLaw D)) (standardLaw D) := by
    have h := (polar_gaussian_law μ x hx).comp (Measure.measurePreserving_swap (μ:=μ) (ν:=standardLaw D)).hasLaw
    exact h.measurePreserving (continuous_snd.norm.smul (continuous_matrixAct (fun p : G×V ↦ p.1) (fun _ ↦ x) continuous_fst continuous_const)).measurable
  have hp := measurePreserving_arrowProdEquivProdArrow G V I (fun _ ↦ μ) (fun _ ↦ standardLaw D)
  exact ((measurePreserving_pi _ _ (fun _ : I ↦ mp)).comp
    (hp.symm (MeasurableEquiv.arrowProdEquivProdArrow G V I))).hasLaw

/-- Exponential comparison for a genuine row of independent Haar unitaries,
with the Gaussian expectation evaluated as the determinant product. -/
theorem haar_row_mgf [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : V) (hx : ‖x‖=1) {W : Matrix I I ℂ} (hW : W.IsHermitian) (hd : ∀ i, W i i = 0)
    (t : ℝ) (ht : ∀ i, t*hW.eigenvalues i < 1) :
    (∫ q : I → G, exp (t*(∫ r : V, ‖r‖ ∂standardLaw D)^2 *
      rowForm W (fun i ↦ matrixAction (q i) x)) ∂Measure.pi fun _ : I ↦ μ) ≤
      (∏ i, (1-t*hW.eigenvalues i)⁻¹)^Fintype.card D := by
  let P := Measure.pi (fun _ : I ↦ μ)
  let R := Measure.pi (fun _ : I ↦ standardLaw D)
  let f := fun p : (I→G)×(I→V) ↦ exp (t * rowForm W (fun i ↦ ‖p.2 i‖ • matrixAction (p.1 i) x))
  let f₀ := fun y : I→V ↦ exp (t*rowForm W y)
  have mf₀ : Measurable f₀ := by unfold f₀ rowForm; fun_prop
  have gauss : (∫ y : I→V, f₀ y ∂R) = (∏ i, (1-t*hW.eigenvalues i)⁻¹)^Fintype.card D := by
    simpa only [f₀, rowForm_coordinates] using array_mgf (D:=D) hW t ht
  have law := polar_row_law (I:=I) μ x hx
  have nonzero : (∫ y : I→V, f₀ y ∂R) ≠ 0 := by
    rw [gauss]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (sub_pos.mpr (ht i)).ne')
  have hi₀ : Integrable f₀ R := by contrapose! nonzero; exact integral_undef nonzero
  have hi : Integrable f (P.prod R) := law.integrable_comp hi₀
  have bound := hi.prod_right_ae.mono fun q h ↦ jensen_row W hd (fun i ↦ matrixAction (q i) x) t h
  have mf (i : I) : Measurable (fun q : I→G ↦ matrixAction (q i) x) :=
    (continuous_matrixAct (fun q : I→G ↦ q i) (fun _ ↦ x) (continuous_apply i) continuous_const).measurable
  have leftInt : Integrable (fun q : I→G ↦ exp (t*(∫ r : V, ‖r‖ ∂standardLaw D)^2 *
      rowForm W (fun i ↦ matrixAction (q i) x))) P := by
    apply hi.integral_prod_left.mono'
    · unfold rowForm; fun_prop
    · simpa [Real.norm_of_nonneg (exp_pos _).le] using bound
  exact (integral_mono_ae leftInt hi.integral_prod_left bound).trans_eq
    ((integral_prod f hi).symm.trans ((law.integral_comp mf₀.aestronglyMeasurable).trans gauss))

#print axioms haar_row_mgf
end
end QECMean


