import DesignMatrices
import ColumnLawFull
import GateTwoBlocks
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MeasureTheory QECC.ColumnLaw MvPolynomial Real Set
open Function (update)
open scoped QECMean
abbrev RotationParam := Bool × Bool × ℝ
abbrev PackedLayer (n : ℕ) := (Fin n → RotationParam) × (Fin (n+1) → ℝ)

def safeFraction (z : ℝ) := max 0 (min 1 z)
theorem safeFraction_mem (z : ℝ) : safeFraction z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
theorem safeFraction_eq {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) : safeFraction z = z := by
  simp [safeFraction,min_eq_right h.2,max_eq_right h.1]

def safeParams {n : ℕ} (t : PackedLayer n) : Signs n × Angles n :=
  ((fun i => (t.1 i).1,fun i => (t.1 i).2.1),(fun i => safeFraction (t.1 i).2.2,t.2))
theorem safeParams_meas (n : ℕ) : Measurable (safeParams (n:=n)) := by unfold safeParams safeFraction; fun_prop

def signedC (t : RotationParam) := signR t.1 * √(safeFraction t.2.2)
def signedS (t : RotationParam) := signR t.2.1 * √(1-safeFraction t.2.2)
def packedTest {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) (t : PackedLayer n) : ℂ :=
  eval (matCoords (sampleLayer n (safeParams t))) p

theorem packedTest_meas {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) :
    Measurable (packedTest p) :=
  (continuous_mat_test p).measurable.comp ((measurable_sampleLayer n).comp (safeParams_meas n))

theorem packedTest_bounded {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) :
    ∃ B : ℝ, ∀ t, ‖packedTest p t‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image (continuous_mat_test p).norm.continuousOn
  exact ⟨B,fun t => hB ⟨sampleLayer n (safeParams t),mem_univ _,rfl⟩⟩

end QECC.Construction
