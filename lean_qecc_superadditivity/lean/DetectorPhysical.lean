import Detector
import DetectorRandom

open Set Metric MeasureTheory QECVerification QECNumbers QECReal QECMean QECC.Construction
open scoped QECMean
noncomputable section
namespace QECDetector

/-- Simultaneous success for the actual five-check physical channel. -/
def successful (q : ArrayQ) : Prop :=
  paperDefect q ≤ 0.433 ∧ gapBound ≤ circuitGap q physicalFlip physicalFlip_isometry ∧
    4/(10:ℝ)^8 < circuitGap q physicalFlip physicalFlip_isometry

theorem successful_of_objective (q : ArrayQ) (h : objective q < 1) : successful q := by
  have hC := below_one (by rfl) q h
  exact ⟨(paperDefect_eq q).trans_le hC, explicit_square_gap q hC⟩

theorem physical_success_from_mean
    (hi : Integrable (fun q : IndexedQ => objective q) (jointLaw (I := ErrorIndex) (haarLaw HalfData)))
    (hm : (∫ q : IndexedQ, objective q ∂jointLaw (I := ErrorIndex) (haarLaw HalfData)) < 2/(10:ℝ)^12) :
    1-2/(10:ℝ)^12 < physicalLaw.real {q : ArrayQ | successful q} := by
  have hp := relabelControls_preserves
  have he : (objective (α := Mask) (κ := ErrorIndex) (D := HalfData)) ∘ relabelControls =
      objective (α := Fin 32) (κ := ErrorIndex) (D := HalfData) := funext relabelControls_objective
  have int : Integrable (fun q : ArrayQ => objective q) physicalLaw := by
    apply (hp.integrable_comp_emb relabelControls.measurableEmbedding).mp
    rwa [he]
  have same := hp.integral_comp relabelControls.measurableEmbedding (fun q : ArrayQ => objective q)
  simp_rw [relabelControls_objective] at same
  exact markov_success physicalLaw objective _ int objective_nonneg successful_of_objective
    (same.symm.trans_lt hm)

end QECDetector
