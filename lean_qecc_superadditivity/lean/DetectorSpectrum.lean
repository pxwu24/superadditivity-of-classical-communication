import DetectorConditional
import DetectorEigen
import ConstructionProbability

open Matrix Finset Set MeasureTheory Metric WithLp
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECDetector
variable {n : ℕ}
local notation "D" => Fin (n+1)
local notation "V" => EuclideanSpace ℂ D
local notation "S" => sphere (0:V) 1

theorem spectral_detector (hn : n+1 = 2^44) (A : Matrix D D ℂ) (hA : A.IsHermitian) {C : ℝ}
    (hC : 0.433 < C) (hl : 0.998*C ≤ ‖A‖) (hu : ‖A‖ ≤ C)
    (ht : ‖A.trace‖ < (n+1:ℝ)/1000) :
    testPoly (n+1) 0.287 / (3:ℝ)^n ≤
      ∫ x : S, testPoly (n+1) (rayleigh A x.val) ∂sphereLaw V := by
  let ev := hA.eigenvalues
  have hnm : (n:ℝ)+1=2^44 := by exact_mod_cast hn
  obtain ⟨i,hi⟩ := norm_eigen_attained hA
  let s : ℝ := if 0 ≤ ev i then 1 else -1
  let e := fun j => s * ev j
  have hsign (x : ℝ) : testPoly (n+1) (s*x) = testPoly (n+1) x := by
    by_cases h : 0 ≤ ev i <;> simp [s,h,testPoly_even]
  have htop : e i = ‖A‖ := by
    change s*ev i = _
    change |ev i| = _ at hi
    by_cases h : 0 ≤ ev i
    · simpa [s,h,abs_of_nonneg h] using hi
    · simpa [s,h,abs_of_neg (lt_of_not_ge h)] using hi
  have htr : -(2^44:ℝ)/1000 ≤ ∑ j, e j := by
    have h := abs_trace_eigen hA
    rw [←h,hnm] at ht
    have z := abs_lt.mp ht
    by_cases hs : 0 ≤ ev i
    · simp only [e,s,if_pos hs,one_mul,ev]; linarith [z.1]
    · simp only [e,s,if_neg hs, neg_one_mul, Finset.sum_neg_distrib,ev]; linarith [z.2]
  have trRest : -0.003*C ≤ (∑ j : Fin n, e (i.succAbove j))/(n:ℝ) := by
    have h := QECC.Construction.orthogonal_trace_lower hC htr (htop.trans_le hu)
    rw [Fin.sum_univ_succAbove _ i, add_sub_cancel_left] at h
    have hdim : (n:ℝ) = 2^44-1 := by linarith
    rw [←hdim] at h
    exact h.le
  let Y := fun x : S => ∑ j, e j * coordWeight j x
  have hY : Continuous Y := by dsimp [Y,coordWeight]; fun_prop
  let μ := sphereLaw V
  let E := projectionCap i
  have hp : μ E ≠ 0 := by
    intro hz
    have h := projectionCap_probability i
    change (μ E).toReal = _ at h
    rw [hz, ENNReal.toReal_zero] at h
    exact (ne_of_lt (by positivity : (0:ℝ) < ((3:ℝ)⁻¹)^n)) h
  have hm : 0.287 ≤ ⨍ x in E, Y x ∂μ := by
    rw [average_eq', Measure.restrict_apply_univ]
    exact cap_conditional_mean i (by omega) e hC (hl.trans_eq htop.symm) trRest
  have contp : Continuous (testPoly (n+1)) := by unfold testPoly QECBudget.evenSum; fun_prop
  have hb := test_lower_cap μ (n+1) E (projectionCap_measurable i) hp Y
    (hY.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((contp.comp hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hm
  change (sphereLaw V).real (projectionCap i) * _ ≤ _ at hb
  rw [projectionCap_probability] at hb
  rw [← sphere_rotation hA.eigenvectorBasis.repr.symm (fun v => testPoly (n+1) (rayleigh A v.val))]
  have he (x : S) : testPoly (n+1) (rayleigh A (onSphere hA.eigenvectorBasis.repr.symm x).val) =
      testPoly (n+1) (Y x) := by
    have v := QECMean.diagonalize hA (hA.eigenvectorBasis.repr.symm x.val)
    change rayleigh A (hA.eigenvectorBasis.repr.symm x.val) = _ at v
    simp only [LinearIsometryEquiv.apply_symm_apply] at v
    change testPoly _ (rayleigh A (hA.eigenvectorBasis.repr.symm x.val)) = _
    rw [v]
    dsimp only [Y,e,coordWeight]
    simp only [mul_assoc, ←Finset.mul_sum, hsign, ev]
  simp_rw [he]
  simpa only [div_eq_inv_mul, inv_pow] using hb

end QECDetector
