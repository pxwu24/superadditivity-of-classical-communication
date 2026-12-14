import DetectorSphereCap
import DetectorJensen

open Set MeasureTheory Measure Metric Finset Real WithLp
open scoped ENNReal BigOperators
noncomputable section
namespace QECDetector
variable {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin (n+1))
local notation "S" => sphere (0:V) 1

def capLaw (i : Fin (n+1)) : Measure S :=
  let μ := sphereLaw V
  (μ (projectionCap i))⁻¹ • μ.restrict (projectionCap i)

private theorem cap_mass_ne (i : Fin (n+1)) : sphereLaw V (projectionCap i) ≠ 0 := by
  intro hz
  have h := projectionCap_probability i
  rw [Measure.real, hz, ENNReal.toReal_zero] at h
  exact (ne_of_lt (by positivity : (0:ℝ) < (3⁻¹:ℝ)^n)) h

instance (i : Fin (n+1)) : IsProbabilityMeasure (capLaw i) := by
  constructor
  simp only [capLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (cap_mass_ne i) (measure_ne_top _ _)

def coordWeight (j : Fin (n+1)) (x : S) := ‖x.val j‖^2

private theorem continuous_coordWeight (j : Fin (n+1)) : Continuous (coordWeight j) := by
  change Continuous (fun x : S => ‖x.val j‖^2)
  fun_prop

private theorem swap_coord (i j l : Fin (n+1)) (hj : i ≠ j) (hl : i ≠ l) :
    (∫ x, coordWeight j x ∂capLaw i) = ∫ x, coordWeight l x ∂capLaw i := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap j l)
  have h := sphere_rotation U ((projectionCap i).indicator (coordWeight j))
  have hf (u : S) : (projectionCap i).indicator (coordWeight j) (onSphere U u) =
      (projectionCap i).indicator (coordWeight l) u := by
    by_cases hx : 2/3 < ‖u.val i‖^2 <;>
      simp [Set.indicator, projectionCap, onSphere, U, coordWeight, Equiv.swap_apply_of_ne_of_ne hj hl,hx]
  simp_rw [hf] at h
  rw [integral_indicator (projectionCap_measurable i), integral_indicator (projectionCap_measurable i)] at h
  simp only [capLaw, integral_smul_measure, h]

theorem cap_conditional_mean (i : Fin (n+1)) (npos : 0<n) (e : Fin (n+1) → ℝ) {C : ℝ}
    (high : 0.433 < C) (top : 0.998*C ≤ e i)
    (tr : -0.003*C ≤ (∑ j : Fin n, e (i.succAbove j))/(n:ℝ)) :
    0.287 ≤ ∫ x, (∑ j, e j * coordWeight j x) ∂capLaw i := by
  let ν := capLaw i
  let a := ∫ x, coordWeight i x ∂ν
  let j0 : Fin n := ⟨0,npos⟩
  let b := ∫ x, coordWeight (i.succAbove j0) x ∂ν
  have eqb (j : Fin n) : (∫ x, coordWeight (i.succAbove j) x ∂ν) = b :=
    swap_coord _ _ _ (Fin.ne_succAbove _ _) (Fin.ne_succAbove _ _)
  have hi (j : Fin (n+1)) : Integrable (coordWeight j) ν :=
    (continuous_coordWeight j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have ha : (2:ℝ)/3 ≤ a := by
    have hs : ∀ᵐ x ∂ν, x ∈ projectionCap i := by
      have ac : ν ≪ (sphereLaw V).restrict (projectionCap i) := Measure.smul_absolutelyContinuous
      apply ac.ae_le
      exact ae_restrict_mem (projectionCap_measurable i)
    have h := integral_mono_ae (integrable_const (2/3:ℝ)) (hi i) (hs.mono fun x hx => le_of_lt hx)
    simpa [a] using h
  have hsum (x : S) : ∑ j, coordWeight j x = 1 :=
    (EuclideanSpace.norm_sq_eq x.val).symm.trans (by rw [mem_sphere_zero_iff_norm.mp x.property, one_pow])
  have htotal : a + n*b = 1 := by
    have h := integral_finsetSum univ (fun j _ => hi j)
    simp_rw [hsum] at h
    rw [Fin.sum_univ_succAbove _ i] at h
    simpa [a,eqb] using h.symm
  have hM : (∫ x, (∑ j, e j * coordWeight j x) ∂ν) =
      e i*a + (∑ j : Fin n, e (i.succAbove j))*b := by
    rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (e j))]
    simp_rw [integral_const_mul]
    rw [Fin.sum_univ_succAbove _ i]
    simp only [eqb, Finset.sum_mul, a]
  rw [hM]
  have hn : (0:ℝ)<n := by exact_mod_cast npos
  have ht := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).mp tr) hb
  have hh := mul_le_mul_of_nonneg_right top (show 0 ≤ a by linarith)
  have hc := mul_le_mul_of_nonneg_left ha (show 0≤C by linarith)
  nlinarith [congrArg (fun z : ℝ => C*z) htotal]

end QECDetector
