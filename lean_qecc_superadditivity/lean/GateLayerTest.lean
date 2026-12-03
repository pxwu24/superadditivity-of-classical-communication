import GateLayerState
import GateLayerSections
import ColumnLawCircuitWord
import GateTwoBlocks
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MeasureTheory QECC.ColumnLaw MvPolynomial Real Set
open Function (update)
open scoped QECMean
theorem packedTest_word {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) (t : PackedLayer n) :
    packedTest p t = wordTest p (signedC ∘ t.1) (signedS ∘ t.1) t.2 := by
  have h := sampledWord_prod (safeParams t) (fun i => safeFraction_mem _)
  change eval (rawCoords (sampleLayer n (safeParams t) : Mat (n+1))) p = _
  rw [← h]
  rfl

private theorem compose_update {I X Y : Type*} [DecidableEq I] (g : X → Y) (r : I → X) (i : I) (t : X) :
    g ∘ update r i t = update (g ∘ r) i (g t) := by
  funext j
  by_cases h : j=i <;> simp [h,Function.comp_def,Function.update_of_ne]

theorem packed_phase_poly {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (r : Fin n → RotationParam) (θ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧ ∀ t : ℝ,
      eval (phaseValues t) q = packedTest p (r,update θ i t) := by
  simpa only [packedTest_word] using word_phase_poly p (signedC ∘ r) (signedS ∘ r) θ i

theorem packed_rotation_poly {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (r : Fin n → RotationParam) (θ : Fin (n+1) → ℝ) (i : Fin n) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧ ∀ t : RotationParam,
      eval (signedValues (signedC t) (signedS t)) q = packedTest p (update r i t,θ) := by
  obtain ⟨q,d,h⟩ := word_rotation_poly p (signedC ∘ r) (signedS ∘ r) θ i
  exact ⟨q,d,fun t => by simpa only [packedTest_word,compose_update] using h (signedC t) (signedS t)⟩

end QECC.Construction
