import MeanHaar
import MeanContinuity

open Matrix Finset Real MeasureTheory ProbabilityTheory QECHaarTrace QECDetector
open scoped Matrix InnerProductSpace
noncomputable section
namespace QECMean
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)
local notation "m" => Fintype.card D
local notation "Ψ" => Fin 32 → I → G
local notation "X" => Metric.sphere (0:V) 1
local notation "W" => Metric.sphere (0:WeightSpace I) 1

theorem fixed_signed_mgf [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (x : X) (w : W)
    (hm : 1<m) (σ : ℝ) (hσ : |σ| ≤ 1) :
    (∫ Q : Ψ, exp (σ*theta m*rayleigh (testMatrix Q w.val) x.val) ∂jointLaw μ) ≤
      exp (32*(m:ℝ)*(-log (1-2/9)-2/9)) := by
  let g := fun q : I → G ↦ exp (σ*(2/9)*((m:ℝ)-1)*rowForm (matrixOf w.val)
    (fun i ↦ matrixAction (q i) x.val))
  have eq (Q : Ψ) : exp (σ*theta m*rayleigh (testMatrix Q w.val) x.val) = ∏ a, g (Q a) := by
    rw [rayleigh_rows, ← Real.exp_sum]; congr 1
    simp only [← Finset.mul_sum]; unfold theta; ring
  simp_rw [eq]
  rw [integral_fintype_prod_eq_pow g]
  have h := haar_row_signed μ x w hm σ hσ
  refine (pow_le_pow_left₀ (integral_nonneg fun q ↦ (exp_pos _).le) h 32).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; norm_num; ring

theorem fixed_test_poly [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : X) (w : W) (hm : 1<m) :
    (∫ Q : Ψ, testPoly m (rayleigh (testMatrix Q w.val) x.val) ∂jointLaw μ) ≤
      exp (32*(m:ℝ)*(-log (1-2/9)-2/9)) := by
  let z := fun Q : Ψ ↦ theta m * rayleigh (testMatrix Q w.val) x.val
  have hpair : Continuous (fun q : Ψ ↦ (q,(w,x))) := continuous_id.prodMk continuous_const
  have hraw := (continuous_test_sample (I:=I) (D:=D)).comp (f:=fun q : Ψ ↦ (q,(w,x))) hpair
  simp only [Function.comp_def] at hraw
  have hc : Continuous z := (continuous_const (y:=theta m)).mul hraw
  have hpos := fixed_signed_mgf μ x w hm 1 (by norm_num)
  have hneg := fixed_signed_mgf μ x w hm (-1) (by norm_num)
  exact expected_truncation (jointLaw μ) (16*m) z hc.measurable
    ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hc.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by simpa [z] using hpos) (by simpa [z] using hneg)

theorem haar_angular_bound [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    [Nontrivial (WeightSpace I)] (hm : 1<m) :
    (∫ Q : Ψ, angularMoment Q ∂jointLaw μ) ≤ exp (32*(m:ℝ)*(-log (1-2/9)-2/9)) := by
  let f := fun z : Ψ × (W×X) ↦ testPoly m (rayleigh (testMatrix z.1 z.2.1.val) z.2.2.val)
  have cp : Continuous (testPoly m) := by unfold testPoly QECBudget.evenSum; fun_prop
  exact integrate_trials (jointLaw μ) (sphereLaw (WeightSpace I)) (sphereLaw V)
    f (cp.comp continuous_test_sample) _ (fun w x ↦ fixed_test_poly μ x w hm)

#print axioms haar_angular_bound
end QECMean