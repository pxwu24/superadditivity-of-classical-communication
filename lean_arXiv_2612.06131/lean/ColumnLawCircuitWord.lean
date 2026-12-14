module
public import ColumnLawSample
public import ColumnLawSections
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure Matrix QECMean
open scoped Matrix QECMean

def supported : (n : ℕ) → Parameters n → Prop
  | 0,p => allowed p.2
  | n+1,p => allowed p.1.2 ∧ supported n p.2

theorem supported_ae (n : ℕ) : ∀ᵐ p ∂parameterLaw n, supported n p := by
  induction n with
  | zero => exact quasiMeasurePreserving_snd.ae (allowed_ae 0)
  | succ n ih =>
    change ∀ᵐ p ∂((signLaw (n+1)).prod (angleLaw (n+1))).prod (parameterLaw n),
      allowed p.1.2 ∧ supported n p.2
    have hl : ∀ᵐ p ∂(signLaw (n+1)).prod (angleLaw (n+1)), allowed p.2 :=
      quasiMeasurePreserving_snd.ae (allowed_ae (n+1))
    exact (quasiMeasurePreserving_fst.ae hl).and (quasiMeasurePreserving_snd.ae ih)

def sampledWord {n : ℕ} (p : Signs n × Angles n) :=
  layerWord (cosine p.1.1 p.2) (sine p.1.2 p.2) p.2.2

theorem sampledWord_prod {n : ℕ} (p : Signs n × Angles n) (h : allowed p.2) :
    (sampledWord p).prod = (sampleLayer n p : Mat (n+1)) := by
  ext i j
  have hw := layerWord_action (cosine p.1.1 p.2) (sine p.1.2 p.2) p.2.2 (Pi.single j 1)
  have hm := layer_action p.1.1 p.1.2 p.2 h (Pi.single j 1)
  have hh := hw.trans hm.symm
  simp only [mulVec_single_one] at hh
  exact congrFun hh i

theorem embed_finComplement {n : ℕ} (V : U (Fin n)) :
    embedMatrix (V : Mat n) = (finComplement n V : Mat (n+1)) := by
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;> rfl

/-- The entire physical matrix word, in multiplication order, including
one-site phases, adjacent rotations and recursively embedded lower levels. -/
def circuitWord : (n : ℕ) → Parameters n → List (Mat (n+1))
  | 0,p => sampledWord p
  | n+1,p => sampledWord p.1 ++ (circuitWord n p.2).map (embedHom (n+1))

theorem circuitWord_prod (n : ℕ) (p : Parameters n) (h : supported n p) :
    (circuitWord n p).prod = (construct n p : Mat (n+1)) := by
  induction n with
  | zero => exact sampledWord_prod _ h
  | succ n ih =>
    rw [circuitWord,List.prod_append,← map_list_prod,sampledWord_prod _ h.1,ih _ h.2]
    change _ * embedMatrix (construct n p.2 : Mat (n+1)) = _
    rw [embed_finComplement]
    rfl

def setRotation {n : ℕ} (p : Signs n × Angles n) (i : Fin n) (e d : Bool) (z : ℝ) : Signs n × Angles n :=
  ((Function.update p.1.1 i e,Function.update p.1.2 i d),Function.update p.2.1 i z,p.2.2)

def setPhase {n : ℕ} (p : Signs n × Angles n) (i : Fin (n+1)) (t : ℝ) : Signs n × Angles n :=
  (p.1,p.2.1,Function.update p.2.2 i t)

theorem sampled_rotation_section {n : ℕ} (p : Signs n × Angles n) (i : Fin n) :
    ∃ L R : List (Mat (n+1)), ∀ e d z,
      sampledWord (setRotation p i e d z) =
        L ++ rotationAt n i (signR e * Real.sqrt z : ℝ) (signR d * Real.sqrt (1-z) : ℝ) :: R := by
  obtain ⟨l,r,h⟩ := layer_rotation_section (cosine p.1.1 p.2) (sine p.1.2 p.2) p.2.2 i
  refine ⟨l,r,?_⟩
  intro e d z
  rw [← h]
  unfold sampledWord
  congr 1 <;> funext j <;> by_cases hj : j=i <;>
    simp [setRotation,cosine,sine,hj,Function.update_of_ne]

theorem sampled_phase_section {n : ℕ} (p : Signs n × Angles n) (i : Fin (n+1)) :
    ∃ L R : List (Mat (n+1)), ∀ t, sampledWord (setPhase p i t) =
      L ++ phaseAt (n+1) i (cis t) :: R := by
  exact layer_phase_section (cosine p.1.1 p.2) (sine p.1.2 p.2) p.2.2 i

/-- Localizing a parameter beneath an arbitrary number of fixed recursion
levels preserves a single variable word factor. -/
theorem section_below {T : Type*} {n : ℕ} (p : Signs (n+1) × Angles (n+1))
    (f : T → Parameters n) (g : T → Mat (n+1)) (l r : List (Mat (n+1)))
    (h : ∀ t, circuitWord n (f t) = l ++ g t :: r) :
    ∃ L R : List (Mat (n+2)), ∀ t, circuitWord (n+1) (p,f t) = L ++ embedMatrix (g t) :: R := by
  refine ⟨sampledWord p ++ l.map (embedHom (n+1)),r.map (embedHom (n+1)),?_⟩
  intro t
  simp [circuitWord,h,List.append_assoc,embedHom]

theorem section_current {T : Type*} {n : ℕ} (p : Parameters n) (f : T → Signs (n+1) × Angles (n+1))
    (g : T → Mat (n+2)) (l r : List (Mat (n+2))) (h : ∀ t, sampledWord (f t) = l ++ g t :: r) :
    ∃ L R : List (Mat (n+2)), ∀ t, circuitWord (n+1) (f t,p) = L ++ g t :: R := by
  refine ⟨l,r ++ (circuitWord n p).map (embedHom (n+1)),?_⟩
  intro t
  simp [circuitWord,h,List.append_assoc]

end QECC.ColumnLaw
