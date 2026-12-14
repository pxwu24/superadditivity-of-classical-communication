import MeanLaw
import MeanTrace
import DetectorObjective
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Matrix QECMean
noncomputable section
namespace QECMean
open QECHaarTrace QECPauli QECDetector
variable {D D' I : Type*} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
  [Fintype I] [DecidableEq I]

def relabelUnitary (e : D ≃ D') : unitary (Matrix D D ℂ) ≃* unitary (Matrix D' D' ℂ) :=
  (Unitary.mapEquiv
    { (Matrix.reindexRingEquiv ℂ e).toMulEquiv with
      map_star' := fun A ↦ (Matrix.conjTranspose_reindex e e A).symm }).toMulEquiv

theorem relabelUnitary_apply (e : D ≃ D') (U : unitary (Matrix D D ℂ)) (i j : D') :
    (relabelUnitary e U : Matrix D' D' ℂ) i j = (U : Matrix D D ℂ) (e.symm i) (e.symm j) := rfl

theorem relabelUnitary_continuous (e : D ≃ D') : Continuous (relabelUnitary e) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j ↦ (continuous_subtype_val : Continuous (fun U : unitary (Matrix D D ℂ) ↦
    (U : Matrix D D ℂ))).matrix_elem (e.symm i) (e.symm j)

theorem relabel_trace (e : D ≃ D') (U : unitary (Matrix D D ℂ)) :
    (relabelUnitary e U : Matrix D' D' ℂ).trace = (U : Matrix D D ℂ).trace :=
  e.symm.sum_comp (fun j ↦ (U : Matrix D D ℂ) j j)

theorem trace_energy_relabel (e : D ≃ D') (Q : Fin 32 → I → unitary (Matrix D D ℂ)) :
    traceEnergy (fun a i ↦ relabelUnitary e (Q a i)) = traceEnergy Q := by
  have trace (a : Fin 32) (i j : I) :
      (((relabelUnitary e (Q a i) : Matrix D' D' ℂ)ᴴ * (relabelUnitary e (Q a j) : Matrix D' D' ℂ))).trace =
      (((Q a i : Matrix D D ℂ)ᴴ * (Q a j : Matrix D D ℂ))).trace := by
    convert relabel_trace e ((Q a i)⁻¹ * Q a j) using 2
    rw [map_mul, map_inv]; rfl
  simp only [traceEnergy, QECReal.relativeAverage, Matrix.trace_smul, Matrix.trace_sum, trace]

private theorem dimension_trace_stats [Nonempty I] (b : ℕ) (hD : Fintype.card D = 2^b)
    (μ : Measure (unitary (Matrix D D ℂ))) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    Integrable (fun Q : Fin 32→I→unitary (Matrix D D ℂ) ↦ traceEnergy Q) (jointLaw μ) ∧
    (∫ Q : Fin 32→I→unitary (Matrix D D ℂ), traceEnergy Q ∂jointLaw μ) =
      (Fintype.card I:ℝ)*(Fintype.card I-1)/32 := by
  let e : D ≃ Bits b := Fintype.equivOfCardEq (by simp [Bits,Fintype.card_pi,hD])
  let f := relabelUnitary e
  have hf : Measurable f := (relabelUnitary_continuous e).measurable
  let ν := μ.map f
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  letI : ν.IsMulLeftInvariant := isMulLeftInvariant_map f.toMulHom hf f.surjective
  have hrow := measurePreserving_pi (fun _ : I ↦ μ) (fun _ : I ↦ ν) (fun _ ↦ hf.measurePreserving μ)
  have law := (measurePreserving_pi (fun _ : Fin 32 ↦ _) (fun _ ↦ _) (fun _ ↦ hrow)).hasLaw
  have hi : Integrable (fun Q : Fin 32 → I → GroupU b ↦ traceEnergy Q) (jointLaw ν) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_trace_sq b ν i j
  have hi' := law.integrable_comp hi
  change Integrable (fun Q : Fin 32 → I → unitary (Matrix D D ℂ) ↦ traceEnergy (fun a i ↦ relabelUnitary e (Q a i))) (jointLaw μ) at hi'
  have h := law.integral_comp hi.aestronglyMeasurable
  change (∫ Q : Fin 32 → I → unitary (Matrix D D ℂ), traceEnergy (fun a i ↦ relabelUnitary e (Q a i)) ∂jointLaw μ) = _ at h
  simp_rw [trace_energy_relabel] at h hi'
  exact ⟨hi',h.trans (mean_trace_energy b ν)⟩

theorem mean_trace_of_dimension [Nonempty I] (b : ℕ) (hD : Fintype.card D = 2^b)
    (μ : Measure (unitary (Matrix D D ℂ))) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ Q : Fin 32→I→unitary (Matrix D D ℂ), traceEnergy Q ∂jointLaw μ) =
      (Fintype.card I:ℝ)*(Fintype.card I-1)/32 := (dimension_trace_stats b hD μ).2

theorem integrable_trace_of_dimension [Nonempty I] (b : ℕ) (hD : Fintype.card D = 2^b)
    (μ : Measure (unitary (Matrix D D ℂ))) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    Integrable (fun Q : Fin 32→I→unitary (Matrix D D ℂ) ↦ traceEnergy Q) (jointLaw μ) :=
  (dimension_trace_stats b hD μ).1

end QECMean