import GateSections
import DesignMatrices
import GateLocalRules
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MvPolynomial QECC.ColumnLaw
open Function (update)
open scoped Matrix

def rawCoords {D : Type} (A : Matrix D D ℂ) (x : MatrixVar D) := mark x.2.2 (A x.1 x.2.1)

theorem matrix_gate_section {D T : Type} [Fintype D] (p : MvPolynomial (MatrixVar D) ℂ)
    (L R : Matrix D D ℂ) (G : T → Matrix D D ℂ) (g : Bool → Matrix D D LocalP)
    (v : T → Bool → ℂ) (aff : ∀ b i j, (g b i j).totalDegree ≤ 1)
    (ok : ∀ t b, (G t).map (mark b) = (g b).map (eval (v t))) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧
      ∀ t, eval (v t) q = eval (rawCoords (L * G t * R)) p := by
  let sub (x : MatrixVar D) := sandwich (L.map (mark x.2.2)) (R.map (mark x.2.2)) (g x.2.2) x.1 x.2.1
  refine ⟨p.eval₂ C sub, affine_substitution_degree p sub (fun x => circuit_one_gate_degree _ _ _ (aff _) _ _), ?_⟩
  intro t
  rw [← eval_assoc]
  apply congrArg (fun vals : MatrixVar D → ℂ => eval vals p)
  funext x
  change eval _ (sandwich _ _ _ _ _) = _
  rw [eval_sandwich, ← ok]
  exact (congrArg (fun A : Matrix D D ℂ => A x.1 x.2.1)
    (show (L * G t * R).map (mark x.2.2) = _ by simp)).symm

end QECC.Construction
