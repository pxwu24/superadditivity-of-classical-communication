module
public import HaarTraceAverage
public import RealCompression
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

namespace QECMean
open MeasureTheory ProbabilityTheory Finset Matrix QECHaarTrace
open scoped Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Joint law for every square matrix in the manuscript, first indexed by the
control string and then by the error label. -/
abbrev jointLaw {G : Type*} [MeasurableSpace G] (μ : Measure G) :=
  Measure.pi (fun _ : Fin 32 ↦ Measure.pi (fun _ : I ↦ μ))

private theorem relative_row {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (i j : I) (hij : i≠j) :
    HasLaw (fun q : I → G ↦ (q i)⁻¹ * q j) μ (Measure.pi (fun _ : I ↦ μ)) := by
  let ν := Measure.pi (fun _ : I ↦ μ)
  have hi : iIndepFun (fun i (q : I → G) ↦ q i) ν :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hp := (hi.indepFun hij).hasLaw_prod
    (measurePreserving_eval (fun _ : I ↦ μ) i).hasLaw
    (measurePreserving_eval (fun _ : I ↦ μ) j).hasLaw
  exact (measurePreserving_snd.comp (measurePreserving_prod_inv_mul μ μ)).hasLaw.comp hp

variable (b : ℕ) [MeasurableSpace (GroupU b)] [BorelSpace (GroupU b)]
  [MeasurableMul₂ (GroupU b)] [MeasurableInv (GroupU b)] (μ : Measure (GroupU b))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

def relativeTrace (i j : I) (q : I → GroupU b) : ℂ :=
  (((q i)⁻¹ * q j : GroupU b) : Mat b).trace

private theorem traceBound (U : GroupU b) : ‖(U : Mat b).trace‖ ≤ (2:ℝ)^b := by
  calc _ ≤ ∑ i, ‖(U : Mat b) i i‖ := norm_sum_le _ _
       _ ≤ ∑ _i : QECPauli.Bits b, (1:ℝ) :=
            sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary U.property i i
       _ = _ := by simp [QECPauli.Bits, Fintype.card_pi]

private theorem relativeTrace_measurable (i j : I) : Measurable (relativeTrace b i j) :=
  (continuous_subtype_val.matrix_trace : Continuous (fun U : GroupU b ↦ (U : Mat b).trace)).measurable.comp
    ((measurable_pi_apply i).inv.mul (measurable_pi_apply j))

theorem trace_of_average (Q : Fin 32 → I → GroupU b) (i j : I) :
    (QECReal.relativeAverage Q i j).trace = (∑ a, relativeTrace b i j (Q a))/32 := by
  simp only [QECReal.relativeAverage, Matrix.trace_smul, Matrix.trace_sum, Fintype.card_fin,
    Complex.real_smul, Nat.cast_ofNat, Complex.ofReal_inv, Complex.ofReal_ofNat,
    div_eq_inv_mul]
  rfl

/-- The expectation of the squared trace of an actual averaged off-diagonal
block is 1/32 under the full independent matrix law. -/
theorem mean_trace_sq (i j : I) (hij : i ≠ j) :
    (∫ Q, ‖(QECReal.relativeAverage Q i j).trace‖^2 ∂jointLaw μ) = 1/32 := by
  let ν := Measure.pi (fun _ : I ↦ μ)
  let X := fun (a : Fin 32) (Q : Fin 32 → I → GroupU b) ↦ relativeTrace b i j (Q a)
  have hc : Continuous (fun U : GroupU b ↦ (U : Mat b).trace) := continuous_subtype_val.matrix_trace
  have intT : Integrable (fun U : GroupU b ↦ (U : Mat b).trace) μ :=
    (integrable_const ((2:ℝ)^b)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (traceBound b))
  have intS : Integrable (fun U : GroupU b ↦ moment (U : Mat b)) μ := by
    apply (integrable_const ((2:ℝ)^b * 2^b)).mono' (hc.mul hc.star).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u ↦ by
      simpa [moment, norm_mul] using mul_self_le_mul_self (norm_nonneg _) (traceBound b u)
  have hr (a : Fin 32) := (relative_row μ i j hij).comp
    (measurePreserving_eval (fun _ : Fin 32 ↦ ν) a).hasLaw
  have ht := haar_trace_moments b μ
  have h := trace_average_32 (jointLaw μ) X
    (iIndepFun_pi (fun _ ↦ (relativeTrace_measurable b i j).aemeasurable))
    (fun a ↦ (hr a).integrable_comp intT)
    (fun a ↦ (hr a).integrable_comp ((integrable_const ((2:ℝ)^b)).mono' hc.star.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by simpa using traceBound b u)))
    (fun a ↦ (hr a).integrable_comp intS)
    (fun a ↦ ((hr a).integral_comp hc.aestronglyMeasurable).trans ht.1)
    (fun a ↦ ((hr a).integral_comp intS.aestronglyMeasurable).trans ht.2)
  have alg (z : ℂ) : z * star z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  simp_rw [alg] at h
  rw [integral_complex_ofReal] at h
  simp_rw [trace_of_average]
  simpa [X, Complex.div_re] using congrArg Complex.re h

theorem integrable_trace_sq (i j : I) :
    Integrable (fun Q ↦ ‖(QECReal.relativeAverage Q i j).trace‖^2) (jointLaw μ) := by
  simp_rw [trace_of_average]
  have meas : Measurable (fun Q : Fin 32 → I → GroupU b ↦ (∑ a, relativeTrace b i j (Q a))/32) :=
    (Finset.measurable_fun_sum _ (fun a _ ↦ (relativeTrace_measurable b i j).comp (measurable_pi_apply a))).div measurable_const
  apply (integrable_const ((2:ℝ)^(2*b))).mono' (meas.norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro Q
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_div]
  have h : ‖∑ a, relativeTrace b i j (Q a)‖ ≤ 32 * (2:ℝ)^b := by
    calc _ ≤ ∑ a, ‖relativeTrace b i j (Q a)‖ := norm_sum_le _ _
         _ ≤ ∑ _a : Fin 32, (2:ℝ)^b := sum_le_sum fun a _ ↦ traceBound b _
         _ = _ := by simp
  have hdiv : ‖∑ a, relativeTrace b i j (Q a)‖ / ‖(32:ℂ)‖ ≤ (2:ℝ)^b := by
    rw [show ‖(32:ℂ)‖=(32:ℝ) by norm_num]
    linarith
  exact (pow_le_pow_left₀ (by positivity) hdiv 2).trans_eq (by rw [mul_comm 2 b, pow_mul])

theorem mean_trace_energy [Nonempty I] :
    (∫ Q, ∑ i : I, ∑ j ∈ univ.erase i, ‖(QECReal.relativeAverage Q i j).trace‖^2 ∂jointLaw μ) =
      (Fintype.card I : ℝ) * (Fintype.card I-1) / 32 := by
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ integrable_trace_sq b μ i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ integrable_trace_sq b μ _ j)]
  have hs (i : I) : (∑ j ∈ univ.erase i, ∫ Q, ‖(QECReal.relativeAverage Q i j).trace‖^2 ∂jointLaw μ) =
      (Fintype.card I-1 : ℝ)/32 := by
    rw [sum_congr rfl (fun j hj ↦ mean_trace_sq b μ i j (ne_of_mem_erase hj).symm)]
    rw [sum_const, Finset.card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  simp_rw [hs]
  simp [div_eq_mul_inv, mul_assoc]

#print axioms mean_trace_energy
end
end QECMean


