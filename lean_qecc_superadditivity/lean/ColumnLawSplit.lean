module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory Real
open scoped ENNReal Matrix

/-- Density and law of a sum of n+1 independent unit exponentials. -/
def gammaDensity (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x^n * exp (-x) / n.factorial)
def gammaRadius (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (gammaDensity n)

/-- Beta(1,n+1), with exactly the density used by the angular recursion. -/
def betaDensity (n : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n:ℝ)+1) * (1-z)^n)
def betaFraction (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (betaDensity n)

def split (p : ℝ × ℝ) : ℝ × ℝ := (p.1*p.2,p.1*(1-p.2))

private def splitDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![p.2,p.1;1-p.2,-p.1]).toContinuousLinearMap

private theorem dsplit (p : ℝ × ℝ) : HasFDerivAt split (splitDeriv p) p := by
  rw [splitDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h₁ := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  have h₂ := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  convert! (h₁.mul h₂).prodMk (h₁.mul ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) p).sub h₂)) using 2 <;>
    simp [add_comm, smul_neg, neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

private theorem det_split (p : ℝ × ℝ) : (splitDeriv p).det = -p.1 := by
  simp only [splitDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

private abbrev S := Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1
private abbrev T := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

private theorem source_image : split '' S = T := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨t,z⟩, ⟨ht,hz,hz'⟩, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨mul_pos ht hz, mul_pos ht (sub_pos.mpr hz')⟩
  · intro ⟨hx,hy⟩
    have h : 0 < x+y := add_pos hx hy
    refine ⟨⟨x+y,x/(x+y)⟩, ⟨h, div_pos hx h, (div_lt_one h).mpr (lt_add_of_pos_right _ hy)⟩, ?_⟩
    apply Prod.ext <;> dsimp [split] <;> field_simp <;> ring

private theorem split_inj : InjOn split S := by
  rintro ⟨t,z⟩ ht ⟨s,w⟩ hs h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  dsimp [split] at a b
  have ht' : 0 < t := ht.1
  have hts : t = s := by linarith
  subst s
  exact Prod.ext rfl (mul_left_cancel₀ ht'.ne' a)

/-- The two-dimensional change of variables from total/fraction to two
positive coordinates. Its Jacobian is the total. -/
private theorem lintegral_split (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ q in T, f q) = ∫⁻ p in S, ENNReal.ofReal p.1 * f (split p) := by
  rw [← source_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ ↦ (dsplit p).hasFDerivWithinAt) split_inj]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  dsimp only
  rw [det_split, abs_neg, abs_of_pos hp.1]

private theorem density_split (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S) :
    gammaDensity (n+1) p.1 * betaDensity n p.2 =
      ENNReal.ofReal p.1 * (gammaDensity 0 (split p).1 * gammaDensity n (split p).2) := by
  obtain ⟨ht,hz,hz'⟩ := hp
  change 0 < p.1 at ht
  unfold gammaDensity betaDensity split
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add]
  have hnon : 0 ≤ 1-p.2 := sub_nonneg.mpr hz'.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul ht.le]
  congr 1
  have he : exp (-(p.1*p.2)) * exp (-(p.1*(1-p.2))) = exp (-p.1) := by
    rw [← exp_add]; congr 1; ring
  rw [← he, mul_pow, pow_succ]
  field_simp

private theorem gamma_meas (n : ℕ) : Measurable (gammaDensity n) := by unfold gammaDensity; fun_prop
private theorem beta_meas (n : ℕ) : Measurable (betaDensity n) := by unfold betaDensity; fun_prop

/-- With independent total Gamma(n+2) and fraction Beta(1,n+1), the split
coordinates are independent Gamma(1) and Gamma(n+1). This is an exact
equality of measures, including the endpoints of the parameter interval. -/
theorem beta_gamma_split (n : ℕ) :
    ((gammaRadius (n+1)).prod (betaFraction n)).map split = (gammaRadius 0).prod (gammaRadius n) := by
  have hm : Measurable split := by unfold split; fun_prop
  unfold gammaRadius betaFraction
  rw [prod_withDensity (gamma_meas _) (beta_meas _),
    prod_withDensity (gamma_meas _) (gamma_meas _), Measure.prod_restrict, Measure.prod_restrict]
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hm hA), ← lintegral_indicator hA]
  change _ = ∫⁻ p in T, A.indicator _ p
  rw [lintegral_split]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  by_cases h : split p ∈ A
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ split ⁻¹' A from h)]
    exact density_split n p hp
  · simp [Set.indicator_of_notMem, h]

end QECC.ColumnLaw
