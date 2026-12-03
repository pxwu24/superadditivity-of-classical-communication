import GateSandwich
import ListsWordEntries
import DesignMatrices
import GateLocalRules
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MvPolynomial QECC.ColumnLaw
open Function (update)
open scoped Matrix

def wordTest {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) : ℂ :=
  eval (rawCoords (layerWord c s θ).prod) p

theorem word_rotation_poly {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (i : Fin n) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧ ∀ u v : ℝ,
      eval (signedValues u v) q = wordTest p (update c i u) (update s i v) θ := by
  obtain ⟨L,R,h⟩ := layer_rotation_section c s θ i
  obtain ⟨q,hd,hq⟩ := matrix_gate_section p L.prod R.prod
    (fun z : ℝ×ℝ => rotationAt n i z.1 z.2) (fun _ => planePoly i.castSucc i.succ)
    (fun z => signedValues z.1 z.2) (fun _ a b => plane_affine _ _ a b) (by
      rintro ⟨u,v⟩ b
      ext r t
      rw [Matrix.map_apply,Matrix.map_apply,rotationAt_entries]
      unfold planePoly
      split_ifs <;> cases b <;> simp [mark,signedValues,localValues])
  refine ⟨q,hd,fun u v => ?_⟩
  simpa only [wordTest,h,List.prod_append,List.prod_cons,mul_assoc] using hq (u,v)

theorem word_phase_poly {n : ℕ} (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧ ∀ t : ℝ,
      eval (phaseValues t) q = wordTest p c s (update θ i t) := by
  obtain ⟨L,R,h⟩ := layer_phase_section c s θ i
  obtain ⟨q,hd,hq⟩ := matrix_gate_section p L.prod R.prod
    (fun θ => phaseAt (n+1) i (cis θ)) (phasePoly i) phaseValues (fun b u v => phase_affine _ u v b) (by
      intro θ b
      ext r t
      simp only [Matrix.map_apply]
      change mark b (phaseAt _ i (phaseValues θ false) r t) = _
      rw [phaseAt_entries _ i (phaseValues θ) false r t]
      unfold phasePoly
      split_ifs <;> cases b <;> simp [mark,phaseValues,localValues])
  refine ⟨q,hd,fun t => ?_⟩
  simpa only [wordTest,h,List.prod_append,List.prod_cons,mul_assoc] using hq t

end QECC.Construction
