import DetectorPhysical
import MeanResult
import ListsSelection

open MeasureTheory QECDetector QECReal QECMean QECC.Construction
open scoped QECMean BigOperators
noncomputable section
namespace QECPaper

theorem physical_haar_objective_mean :
    (∫ q : ArrayQ, objective q ∂physicalLaw) < 2/(10:ℝ)^12 := by
  have eq := relabelControls_preserves.integral_comp relabelControls.measurableEmbedding (fun q : ArrayQ => objective q)
  simp_rw [relabelControls_objective] at eq
  exact eq.symm.trans_lt (haar_mean (Fintype.card_fin _) (Fintype.card_fin _))

/-- A Haar family of the 32 × 2^17 physical error parameters gives the
published defect and tensor-square entropy gap with the claimed probability. -/
theorem random_physical_channel :
    1 - 2/(10:ℝ)^12 < physicalLaw.real {q : ArrayQ | successful q} :=
  physical_success_from_mean (integrable_objective (Fintype.card_fin _) (Fintype.card_fin _))
    (haar_mean (Fintype.card_fin _) (Fintype.card_fin _))

/-- Nonconstructive existence for the actual 50-qubit code, with no defect,
quadrature or selection assumptions. -/
theorem exists_physical_channel :
    ∃ q : ArrayQ, paperDefect q ≤ 0.433 ∧
      QECNumbers.gapBound ≤ circuitGap q physicalFlip physicalFlip_isometry ∧
      4/(10:ℝ)^8 < circuitGap q physicalFlip physicalFlip_isometry := by
  obtain ⟨r,hr⟩ := exists_small_objective (D := HalfData) (I := ErrorIndex)
    (Fintype.card_fin _) (Fintype.card_fin _)
  refine ⟨relabelControls r,successful_of_objective _ ?_⟩
  rw [relabelControls_objective]
  exact hr.trans (by norm_num)

/-- The published first-admissible-digit rule succeeds for a gate decoding
whose positive finite quadrature reproduces the actual Haar mean of H. -/
theorem selected_physical_channel_of_exact_mean (ls : List GateList)
    (decode : Digits ls → ArrayQ)
    (exactMean : (∑ u, leafWeight ls u * objective (decode u)) =
      ∫ q : ArrayQ, objective q ∂physicalLaw) :
    successful (decode (selectedDigits ls (objective ∘ decode))) := by
  apply successful_of_objective
  apply selected_array_certificate ls decode objective
  exact exactMean.trans_lt (physical_haar_objective_mean.trans (by norm_num))

#print axioms random_physical_channel
#print axioms exists_physical_channel
end QECPaper
