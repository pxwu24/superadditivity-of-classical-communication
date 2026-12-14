module
public import MeanGaussian
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace QECMean
open Real MeasureTheory Finset WithLp
open scoped ENNReal
noncomputable section
variable (I : Type*) [Fintype I] [Nonempty I]
local notation "V" => EuclideanSpace ℂ I
local notation "m" => Fintype.card I

/-- Exact radial moments of the Cartesian complex Gaussian, from polar
integration of the defining density. The dimension is complex dimension. -/
theorem radial_moment (p : ℕ) :
    (∫ z : V, ‖z‖^p ∂standardLaw I) =
      Gamma ((2*(m:ℝ)+p)/2) / Gamma m := by
  let μ := cartesianVolume I
  have hm : 0 < m := Fintype.card_pos
  have hd : Module.finrank ℝ V = 2*m := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex, finrank_euclideanSpace]
  let c := π⁻¹^m * ((2*m : ℕ):ℝ) * μ.real (Metric.ball 0 1) / 2
  have raw (j : ℕ) : (∫ z : V, ‖z‖^j ∂standardLaw I) = c * Gamma ((2*(m:ℝ)+j)/2) := by
    have hn : 1 ≤ 2*m := by omega
    let n := 2*m-1+j
    have hnR : (n:ℝ) = 2*(m:ℝ)-1+j := by
      simp [n, Nat.cast_sub hn]
    have hg := integral_rpow_mul_exp_neg_rpow (p := (2:ℝ)) (q := (n:ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    simp only [Real.rpow_natCast, show (2:ℝ)=((2:ℕ):ℝ) from rfl] at hg
    rw [standardLaw, integral_withDensity_eq_integral_toReal_smul
      (by unfold gaussWeight; fun_prop) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _]
    have gw (z : V) : 0 ≤ gaussWeight I z := by unfold gaussWeight; positivity
    simp only [ENNReal.toReal_ofReal (gw _), smul_eq_mul]
    change (∫ z : V, (π⁻¹^m * exp (-‖z‖^2)) * ‖z‖^j ∂μ) = _
    rw [show (fun z : V ↦ π⁻¹^m * exp (-‖z‖^2) * ‖z‖^j) =
      (fun z ↦ π⁻¹^m * (‖z‖^j * exp (-‖z‖^2))) by funext z; ring, integral_const_mul,
      integral_fun_norm_addHaar μ (fun r : ℝ ↦ r^j * exp (-r^2)), hd]
    simp only [smul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← pow_add]
    change π⁻¹ ^ m * ((2*m:ℕ):ℝ) * μ.real (Metric.ball (0:V) 1) *
      (∫ r in Set.Ioi (0:ℝ), r^n * exp (-r^2)) = _
    rw [hg, hnR]
    dsimp [c]
    rw [show 2*(m:ℝ)-1+j+1 = 2*m+j by ring]
    ring
  have h0 := raw 0
  simp at h0
  rw [raw, eq_div_iff (Gamma_pos_of_pos (by exact_mod_cast hm)).ne']
  linear_combination -Gamma ((2*(m:ℝ)+p)/2) * h0

def radius (z : V) : ℝ := ‖z‖ / √(m:ℝ)

theorem radial_second_fourth :
    (∫ z, (radius I z)^2 ∂standardLaw I) = 1 ∧
    (∫ z, (radius I z)^4 ∂standardLaw I) = 1 + 1/(m:ℝ) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg := (Gamma_pos_of_pos hm).ne'
  have h1 := radial_moment I 2
  have h2 := radial_moment I 4
  rw [show (2*(m:ℝ)+(2:ℕ))/2 = m+1 by push_cast; ring, Gamma_add_one hm.ne'] at h1
  rw [show (2*(m:ℝ)+(4:ℕ))/2 = (m+1)+1 by push_cast; ring,
    Gamma_add_one (by positivity : (m:ℝ)+1 ≠ 0), Gamma_add_one hm.ne'] at h2
  have hs : (√(m:ℝ))^4 = (m:ℝ)^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_sqrt hm.le]
  simp only [radius, div_pow, integral_div, sq_sqrt hm.le, hs, h1, h2]
  constructor <;> field_simp <;> ring

theorem squared_mean_radius_lower : 1-(1:ℝ)/m ≤ (∫ z, radius I z ∂standardLaw I)^2 := by
  let R := radius I
  let ν := standardLaw I
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ⟨h₂,h₄⟩ := radial_second_fourth I
  have i₂ : Integrable (fun z ↦ R z^2) ν := by
    by_contra h; rw [integral_undef h] at h₂; norm_num at h₂
  have i₄ : Integrable (fun z ↦ R z^4) ν := by
    by_contra h; rw [integral_undef h] at h₄; linarith [one_div_pos.mpr hm]
  have non (z : V) : 0 ≤ R z := by dsimp [R, radius]; positivity
  have iR : Integrable R ν := by
    apply ((integrable_const 1).add i₂).mono'
    · exact (continuous_norm.div_const _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (non z)]; change R z ≤ 1+R z^2; nlinarith [sq_nonneg (R z-1)]
  have one : Integrable (fun _ : V ↦ (1:ℝ)) ν := integrable_const _
  have bound (z : V) : R z^2-2*R z+1 ≤ R z^4-2*R z^2+1 := by
    have h := mul_nonneg (sq_nonneg (R z-1)) (mul_nonneg (non z) (add_nonneg (non z) (by norm_num : (0:ℝ)≤2)))
    nlinarith
  have hi := integral_mono ((i₂.sub (iR.const_mul 2)).add one)
    ((i₄.sub (i₂.const_mul 2)).add one) bound
  change (∫ z, R z^2 - 2 * R z+1 ∂ν) ≤ ∫ z, R z^4 - 2*R z^2+1 ∂ν at hi
  rw [integral_add (show Integrable (fun z ↦ R z^2-2*R z) ν from i₂.sub (iR.const_mul 2)) one,
    integral_add (show Integrable (fun z ↦ R z^4-2*R z^2) ν from i₄.sub (i₂.const_mul 2)) one,
    integral_sub i₂ (show Integrable (fun z ↦ 2*R z) ν from iR.const_mul 2),
    integral_sub i₄ (show Integrable (fun z ↦ 2*R z^2) ν from i₂.const_mul 2), integral_const_mul,
    integral_const_mul, h₂, h₄] at hi
  change 1-(1:ℝ)/m ≤ (∫ z, R z ∂ν)^2
  linarith [sq_nonneg ((∫ z, R z ∂ν)-1)]

#print axioms squared_mean_radius_lower

theorem raw_radius_lower : (m:ℝ)-1 ≤ (∫ z : V, ‖z‖ ∂standardLaw I)^2 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := squared_mean_radius_lower I
  simp only [radius, integral_div, div_pow, sq_sqrt hm.le] at h
  field_simp [hm.ne'] at h
  linarith
end
end QECMean
