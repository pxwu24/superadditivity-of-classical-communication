import MeanBudget
import DetectorObjective
import MeanTrace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

namespace QECMean
open MeasureTheory ProbabilityTheory Set QECDetector QECHaarTrace
open scoped Matrix
noncomputable section

/-- Fubini for the two test spheres and the independently selected matrices. -/
theorem integrate_trials {Ω X Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Ω] [SecondCountableTopology X]
    [SecondCountableTopology Y] [CompactSpace Ω] [CompactSpace X] [CompactSpace Y]
    (P : Measure Ω) (ν : Measure X) (η : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (F : Ω×(X×Y) → ℝ) (hc : Continuous F) (B : ℝ)
    (h : ∀ x y, (∫ q, F (q,x,y) ∂P) ≤ B) :
    (∫ q, ∫ x, ∫ y, F (q,x,y) ∂η ∂ν ∂P) ≤ B := by
  have fl (q : Ω) : Integrable (fun z : X×Y ↦ F (q,z)) (ν.prod η) :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have joint : Integrable F (P.prod (ν.prod η)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eqi (q : Ω) : (∫ x, ∫ y, F (q,x,y) ∂η ∂ν) = ∫ z : X×Y, F (q,z) ∂ν.prod η :=
    (integral_prod _ (fl q)).symm
  simp_rw [eqi]
  rw [integral_integral_swap (f:= fun q z ↦ F (q,z)) joint]
  exact (integral_mono joint.swap.integral_prod_left (integrable_const B) (fun z ↦ h z.1 z.2)).trans_eq
    (by simp)

/-- The nested angular average of a continuous statistic is integrable on the
joint matrix probability space. -/
theorem integrable_trials {Ω X Y : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Ω] [SecondCountableTopology X]
    [SecondCountableTopology Y] [CompactSpace Ω] [CompactSpace X] [CompactSpace Y]
    (P : Measure Ω) (ν : Measure X) (η : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (F : Ω×(X×Y) → ℝ) (hc : Continuous F) :
    Integrable (fun q ↦ ∫ x, ∫ y, F (q,x,y) ∂η ∂ν) P := by
  have j : Integrable F (P.prod (ν.prod η)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply j.integral_prod_left.congr
  refine Filter.Eventually.of_forall fun q ↦ integral_prod _ ?_
  exact (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- All prefactors, both expectations and the published threshold, in the
notation of equation (16). Only the angular expectation remains as input. -/
theorem objective_mean_of_angular {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [MeasurableSpace (GroupU 44)] [BorelSpace (GroupU 44)]
    [MeasurableMul₂ (GroupU 44)] [MeasurableInv (GroupU 44)] (μ : Measure (GroupU 44))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hk : Fintype.card κ = 2^17)
    (hi : Integrable (fun Q : Fin 32 → κ → GroupU 44 ↦ angularMoment Q) (jointLaw μ))
    (ha : (∫ Q : Fin 32 → κ → GroupU 44, angularMoment Q ∂jointLaw μ) ≤
      Real.exp (32 * (2^44:ℝ) * (-Real.log (1-2/9)-2/9))) :
    (∫ Q : Fin 32 → κ → GroupU 44, objective Q ∂jointLaw μ) < 2/(10:ℝ)^12 := by
  let m0 := 2^44
  have hm : Fintype.card (QECPauli.Bits 44) = 2^44 := by simp [QECPauli.Bits, Fintype.card_pi]
  have hm1 : 1 ≤ m0 := by norm_num [m0]
  have hp := QECBudget.construction_truncation m0 hm1
  change Real.exp (0.287*(64/9)*((m0:ℝ)-1))/4 ≤ QECBudget.evenSum _ _ at hp
  have hpoly : testPoly m0 0.287 = QECBudget.evenSum (16*m0) (0.287*(64/9)*((m0:ℝ)-1)) := by
    unfold testPoly theta; congr 1; ring
  have hf := first_term_bound (m:=m0) (k:=2^17) hm1 (by norm_num [m0]) (testPoly m0 0.287) (∫ Q : Fin 32 → κ → GroupU 44, angularMoment Q ∂jointLaw μ)
    (hpoly ▸ hp) (by simpa only [m0,Nat.cast_pow,Nat.cast_ofNat] using ha)
  have htrace : Integrable (fun Q : Fin 32 → κ → GroupU 44 ↦ traceEnergy Q) (jointLaw μ) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_trace_sq 44 μ i j
  have ht := mean_trace_energy (I:=κ) 44 μ
  change (∫ Q, traceEnergy Q ∂jointLaw μ) = _ at ht
  unfold objective
  simp only [hm,hk]
  rw [integral_add (hi.const_mul _) (htrace.const_mul _), integral_const_mul, integral_const_mul, ht]
  apply QECBudget.haar_mean_budget
  · simpa only [m0, Nat.cast_pow, Nat.cast_ofNat] using hf
  · rw [hk]; push_cast; norm_num

end
end QECMean

