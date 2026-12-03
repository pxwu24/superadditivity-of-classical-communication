import DetectorObjective
import RealChannel
import MeanLaw
import MeanTrace

open Matrix Finset Set Metric MeasureTheory QECReal QECC.Construction QECVerification QECMean
open scoped Matrix Matrix.Norms.L2Operator BigOperators QECMean
noncomputable section
namespace QECDetector
variable {α β κ D : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] [Fintype D] [DecidableEq D]

/-- The display (16) is invariant under relabelling the 32 controls. -/
theorem objective_reindex (e : β ≃ α) (Q : α → κ → unitary (Matrix D D ℂ)) :
    objective (fun a => Q (e a)) = objective Q := by
  have h : relativeAverage (fun a => Q (e a)) = relativeAverage Q := by
    funext i j
    unfold relativeAverage
    rw [Fintype.card_congr e]
    exact congrArg (_ • ·) (e.sum_comp (fun a => (Q a i : Matrix D D ℂ)ᴴ * (Q a j : Matrix D D ℂ)))
  simp only [objective,traceEnergy,angularMoment,testMatrix,h]

/-- A measurable representative of H suffices. The detected set itself may
be bounded below by monotonicity even before its measurability is established. -/
theorem markov_success {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : Ω → ℝ) (good : Set Ω) (hi : Integrable H μ)
    (hnon : ∀ x, 0 ≤ H x) (detect : ∀ x, H x < 1 → x ∈ good) {ε : ℝ}
    (hm : (∫ x, H x ∂μ) < ε) : 1-ε < μ.real good := by
  let F := hi.aemeasurable.mk H
  let B := {x | 1 ≤ F x}
  have hF : H =ᵐ[μ] F := hi.aemeasurable.ae_eq_mk
  have hB : MeasurableSet B := measurableSet_le measurable_const hi.aemeasurable.measurable_mk
  have hb : μ.real B ≤ ∫ x, H x ∂μ := by
    have q : B.indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] H := by
      filter_upwards [hF] with x hx
      by_cases h : x ∈ B
      · simpa only [Set.indicator_of_mem h,hx] using (show 1 ≤ F x from h)
      · simpa only [Set.indicator_of_notMem h] using hnon x
    simpa [integral_indicator_const _ hB] using integral_mono_ae ((integrable_const _).indicator hB) hi q
  have hG : Bᶜ ≤ᵐ[μ] good := by
    filter_upwards [hF] with x hx
    intro h
    exact detect x (hx ▸ (not_le.mp (show ¬ 1 ≤ F x from h)))
  have h := measure_mono_ae hG
  have hr := ENNReal.toReal_mono (measure_ne_top μ good) h
  change μ.real Bᶜ ≤ μ.real good at hr
  rw [measureReal_compl hB,probReal_univ] at hr
  linarith

def paperDefect (Q : ArrayQ) : ℝ := knillLaflammeDefect (finiteError Q 0)

theorem paperDefect_eq (Q : ArrayQ) :
    paperDefect Q = sSup (Set.range (fun W : {W : Matrix ErrorIndex ErrorIndex ℂ // admissible W} =>
      ‖weighted (relativeAverage Q) W.val‖)) := defect_of_relative_average Q 0

private theorem circuit_defect_eq {α D : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype D] [DecidableEq D] [Nonempty D] (Q : α → ErrorIndex → unitary (Matrix D D ℂ))
    (F : α → Matrix (D ⊕ D) (D ⊕ D) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1)
    (invol : ∀ a, F a * F a = 1) :
    QECPaper.codeDefect (circuitUnitary Q F hF) (circuitEncoder F) =
      knillLaflammeDefect (finiteError Q 0) := by
  have h (i : ErrorIndex) : (circuitUnitary Q F hF i : Physical (nReg α D)) * circuitEncoder F =
      finiteError Q 0 i := by
    simp [circuitUnitary,circuitEncoder,Matrix.submatrix_mul_equiv,physical_error_on_code,invol,finiteError]
  simp only [QECPaper.codeDefect,h]

theorem paperDefect_is_physical (Q : ArrayQ) :
    QECPaper.codeDefect (circuitUnitary Q physicalFlip physicalFlip_isometry) (circuitEncoder physicalFlip) =
      paperDefect Q := circuit_defect_eq Q physicalFlip physicalFlip_isometry physicalFlip_square

/-- Every one of the 32 × 2^17 physical unitaries has independent probability Haar law. -/
def physicalLaw : Measure ArrayQ :=
  Measure.pi fun _ : Mask => Measure.pi fun _ : ErrorIndex => haarLaw HalfData

instance : IsProbabilityMeasure physicalLaw := by unfold physicalLaw; infer_instance

def controlLabels : Mask ≃ Fin 32 :=
  Fintype.equivOfCardEq (by simp [Mask, Fintype.card_pi])

abbrev IndexedQ := Fin 32 → ErrorIndex → unitary (Matrix HalfData HalfData ℂ)
def relabelControls : IndexedQ ≃ᵐ ArrayQ :=
  MeasurableEquiv.piCongrLeft (fun _ : Mask => ErrorIndex → unitary (Matrix HalfData HalfData ℂ))
    controlLabels.symm

theorem relabelControls_preserves :
    MeasurePreserving relabelControls (jointLaw (I := ErrorIndex) (haarLaw HalfData)) physicalLaw :=
  measurePreserving_piCongrLeft (fun _ : Mask => Measure.pi (fun _ : ErrorIndex => haarLaw HalfData))
    controlLabels.symm

theorem relabelControls_objective (q : IndexedQ) : objective (relabelControls q) = objective q := by
  have he : relabelControls q = fun a => q (controlLabels a) := by
    funext a
    obtain ⟨t,rfl⟩ := controlLabels.symm.surjective a
    simp [relabelControls, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [he, objective_reindex]

end QECDetector
