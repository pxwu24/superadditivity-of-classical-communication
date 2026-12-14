module
public import ColumnLawSplit
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory Real
open scoped ENNReal Matrix

def phase : Measure ℝ := (volume.restrict (Ioo (-π) π)).withDensity fun _ ↦
  ENNReal.ofReal (1 / (2*π))
def gaussDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (π⁻¹ * exp (-‖z‖^2))
def gauss : Measure ℂ := volume.withDensity gaussDensity

def cis (θ : ℝ) : ℂ := (cos θ : ℂ) + (sin θ : ℂ) * Complex.I
def fromRadiusPhase (p : ℝ × ℝ) : ℂ := (√p.1 : ℂ) * cis p.2

private abbrev cyl := Ioi (0:ℝ) ×ˢ Ioo (-π) π
private def sqRad (p : ℝ × ℝ) : ℝ × ℝ := (p.1^2,p.2)
private def dsqRad (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![2*p.1,0;0,1]).toContinuousLinearMap
private theorem derivative_sqRad (p : ℝ × ℝ) : HasFDerivAt sqRad (dsqRad p) p := by
  rw [dsqRad, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜:=ℝ) ((hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).pow 2) (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)) using 2 <;>
    simp [two_smul, two_mul]
private theorem square_substitution (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ q in cyl, f q) = ∫⁻ p in cyl, ENNReal.ofReal (2*p.1) * f (sqRad p) := by
  have hs : sqRad '' cyl = cyl := by
    ext ⟨x,θ⟩
    constructor
    · rintro ⟨⟨r,a⟩, hr, h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨sq_pos_of_pos hr.1,hr.2⟩
    · intro hx
      exact ⟨⟨√x,θ⟩, ⟨Real.sqrt_pos.mpr hx.1,hx.2⟩, Prod.ext (Real.sq_sqrt hx.1.le) rfl⟩
  have hinj : InjOn sqRad cyl := by
    rintro ⟨x,θ⟩ hx ⟨y,φ⟩ hy h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext ((sq_eq_sq₀ hx.1.le hy.1.le).mp he) rfl
  conv_lhs => rw [← hs]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioi.prod measurableSet_Ioo) (fun x _ ↦ (derivative_sqRad x).hasFDerivWithinAt) hinj]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have h : (dsqRad p).det = 2*p.1 := by
    simp [dsqRad, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  dsimp only
  rw [h, abs_of_pos (mul_pos two_pos hp.1)]

/-- A unit exponential squared radius, independent of a uniform phase,
gives exactly the standard complex Gaussian law with density π⁻¹ exp(-|z|²). -/
theorem gaussian_radius_phase : ((gammaRadius 0).prod phase).map fromRadiusPhase = gauss := by
  have hm : Measurable fromRadiusPhase := by unfold fromRadiusPhase cis; fun_prop
  have hg : Measurable (gammaDensity 0) := by unfold gammaDensity; fun_prop
  unfold gammaRadius phase gauss
  rw [prod_withDensity hg measurable_const, Measure.prod_restrict]
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hm hA), ← lintegral_indicator hA]
  change (∫⁻ p in cyl, (fromRadiusPhase ⁻¹' A).indicator
    (fun q : ℝ × ℝ ↦ gammaDensity 0 q.1 * ENNReal.ofReal (1 / (2*π))) p) = _
  rw [square_substitution, ← Complex.lintegral_comp_polarCoord_symm (A.indicator gaussDensity)]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hpos : 0 < p.1 := hp.1
  have hφ : fromRadiusPhase (sqRad p) = Complex.polarCoord.symm p := by
    simp [fromRadiusPhase, sqRad, cis, Complex.polarCoord_symm_apply, sqrt_sq hp.1.le]
  by_cases h : Complex.polarCoord.symm p ∈ A
  · have hv : sqRad p ∈ fromRadiusPhase ⁻¹' A := by simpa [Set.mem_preimage, hφ] using h
    simp only [Set.indicator_of_mem h, Set.indicator_of_mem hv, smul_eq_mul]
    simp only [sqRad, gammaDensity, gaussDensity, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
      div_one, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hp.1.le]
    congr 1
    field_simp
  · have hv : sqRad p ∉ fromRadiusPhase ⁻¹' A := by simpa [Set.mem_preimage, hφ] using h
    simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem h, smul_zero, mul_zero]

end QECC.ColumnLaw
