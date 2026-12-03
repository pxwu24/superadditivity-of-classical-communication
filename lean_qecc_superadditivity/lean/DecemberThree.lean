import FullSelection
import GateLayerDesign

/-! Theorem 2 for the explicitly ordered arrays in the December 3
manuscript. All gate lists, weights, and comparisons are definitions. -/
namespace QECPaper
open QECC.Construction QECDetector QECReal QECNumbers MeasureTheory QECMean
open scoped QECMean

theorem december3_gate_design (j : ℕ) (hj : j≤topLevel) :
    LayerDesign fejerIndex (64*2^44) j (hj.trans printed_support) := by
  apply exact_layer
  · norm_num [fejerIndex]
  · have h : (64*2^44)/2+topLevel < 2*fejerIndex+1 := by norm_num [topLevel,fejerIndex]
    omega

/-- Lemma 2 for the actual decoder, averaging all coordinates of the array. -/
theorem december3_lists_mean :
    meanFor printedPhysical objective =
      ∫ q : IndexedQ, objective q ∂jointLaw (haarLaw HalfData) :=
  printed_mean_of_layer_design december3_gate_design

/-- No defect, Haar-mean, gate-design or initial objective hypothesis. -/
theorem december3_deterministic_channel :
    paperDefect chosenArray ≤ 0.433 ∧
      gapBound ≤ circuitGap chosenArray physicalFlip physicalFlip_isometry ∧
      4/10^8 < circuitGap chosenArray physicalFlip physicalFlip_isometry := by
  exact chosen_physical_of_layer_design december3_gate_design

#print axioms december3_deterministic_channel
end QECPaper
