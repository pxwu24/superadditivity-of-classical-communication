import DetectorPolar
import SphereScalar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

noncomputable section
namespace QECSphereMoments
open Finset Set Metric Real MeasureTheory WithLp
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Fintype I]

def monomial (B : OrthonormalBasis I ℝ E) (a : I → ℕ) (x : E) := ∏ i, (B.repr x i)^(a i)

theorem monomial_smul (B : OrthonormalBasis I ℝ E) (a : I → ℕ) (t : ℝ) (x : E) :
    monomial B a (t • x) = t^(∑ i,a i) * monomial B a x := by
  simp [monomial, PiLp.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem cartesian_moment (B : OrthonormalBasis I ℝ E) (a : I → ℕ) :
    (∫ x : E, monomial B a x * exp (-‖x‖^2)) = ∏ i, scalarMoment (a i) := by
  let e := B.measurableEquiv.trans (MeasurableEquiv.toLp 2 (I → ℝ)).symm
  have hp : MeasurePreserving e := (PiLp.volume_preserving_ofLp I).comp B.measurePreserving_repr
  let F (v : I → ℝ) := ∏ i, (v i)^a i * exp (-(v i)^2)
  have he (x : E) : monomial B a x * exp (-‖x‖^2) = F (e x) := by
    have hn : ‖x‖^2 = ∑ i, (B.repr x i)^2 := by
      simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq (B.repr x)
    rw [hn, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact (Finset.prod_mul_distrib).symm
  simp_rw [he]
  rw [hp.integral_comp e.measurableEmbedding F]
  exact integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) ↦ t ^ a i * exp (-t^2))

def radiusIntegral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : ℕ) := ∫ x : E, ‖x‖^p * exp (-‖x‖^2)

theorem radius_factor (p : ℕ) :
    radiusIntegral E p = (((Module.finrank ℝ E : ℕ):ℝ) * volume.real (ball (0:E) 1) / 2) *
      Gamma ((((Module.finrank ℝ E : ℕ):ℝ)+p)/2) := by
  let D := Module.finrank ℝ E
  have hd : 0 < D := Module.finrank_pos
  have hh := halfLine (D-1+p)
  have hn : ((D-1+p:ℕ):ℝ)+1 = (D:ℝ)+p := by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]; push_cast; ring
  rw [radiusIntegral, integral_fun_norm_addHaar volume (fun r : ℝ ↦ r^p * exp (-r^2))]
  simp only [smul_eq_mul,nsmul_eq_mul,← mul_assoc,← pow_add]
  change (D:ℝ) * volume.real (ball (0:E) 1) *
    (∫ r in Ioi (0:ℝ), r^(D-1+p)*exp (-r^2)) = _
  rw [hh,hn]
  ring

theorem radius_pos (p : ℕ) : 0 < radiusIntegral E p := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hm : 0 < volume.real (ball (0:E) 1) := by
    rw [Measure.real,ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos _ _ zero_lt_one, measure_ball_lt_top⟩
  rw [radius_factor]
  exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))

/-- Angular/radial factorization for the paper's sphere law in any
orthonormal basis. Every coordinate inside the integral is a genuine
coordinate of that same normalized surface measure. -/
theorem sphere_raw (B : OrthonormalBasis I ℝ E) (a : I → ℕ) :
    (∫ u : sphere (0:E) 1, monomial B a u.val ∂QECDetector.sphereLaw E) =
      (∏ i, scalarMoment (a i))/radiusIntegral E (∑ i,a i) := by
  let p := ∑ i,a i
  let R := radiusIntegral E p
  have hr : R ≠ 0 := (radius_pos p).ne'
  let g (r : ℝ) := r^p * exp (-r^2) / R
  have hg : (∫ x : E, g ‖x‖) = 1 := by
    change (∫ x : E, (‖x‖^p * exp (-‖x‖^2))/R)=1
    rw [integral_div]; exact div_self hr
  have hh := QECDetector.normalized_radial volume (fun u ↦ monomial B a u.val) g hg
  rw [← hh,← cartesian_moment B a,← integral_div]
  have eqn (x : ({(0:E)}ᶜ : Set E)) :
      monomial B a (homeomorphUnitSphereProd E x).1.val * g ‖x.val‖ =
        (monomial B a x.val * exp (-‖x.val‖^2))/R := by
    have hx : ‖x.val‖ • (homeomorphUnitSphereProd E x).1.val = x.val := by
      simpa only [homeomorphUnitSphereProd_symm_apply_coe,homeomorphUnitSphereProd_apply_snd_coe,div_one] using
        congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
    have mh := monomial_smul B a ‖x.val‖ (homeomorphUnitSphereProd E x).1.val
    rw [hx] at mh
    rw [mh]
    unfold g
    dsimp [p]; ring
  simp_rw [eqn]
  rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E ↦
    (monomial B a x * exp (-‖x‖^2))/R),restrict_compl_singleton]

end QECSphereMoments
