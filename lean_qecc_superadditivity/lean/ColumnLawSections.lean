module
public import ColumnLawWord
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Matrix Function
open scoped Matrix

/-- The i-th rotation gate seen at full matrix size. -/
def rotationAt : (n : ℕ) → Fin n → ℂ → ℂ → Mat (n+1)
  | 0,i => Fin.elim0 i
  | n+1,i => Fin.cases (headGate n) (fun j c s ↦ embedMatrix (rotationAt n j c s)) i

/-- The i-th one-site phase gate seen at full matrix size. -/
def phaseAt : (n : ℕ) → Fin n → ℂ → Mat n
  | 0,i => Fin.elim0 i
  | n+1,i => Fin.cases (headPhase n) (fun j z ↦ embedMatrix (phaseAt n j z)) i

theorem rotationWord_section (n : ℕ) (i : Fin n) (c s : Fin n → ℂ) :
    ∃ L R : List (Mat (n+1)), ∀ u v,
      rotationWord n (update c i u) (update s i v) = L ++ rotationAt n i u v :: R := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine ⟨(rotationWord n (Fin.tail c) (Fin.tail s)).map (embedHom (n+1)),[],?_⟩
      intro u v
      simp [rotationWord,rotationAt,Fin.tail_update_zero]
    · obtain ⟨l,r,h⟩ := ih j (Fin.tail c) (Fin.tail s)
      refine ⟨l.map (embedHom (n+1)), r.map (embedHom (n+1)) ++ [headGate n (c 0) (s 0)],?_⟩
      intro u v
      simp [rotationWord,rotationAt,Fin.tail_update_succ,h,Function.update_of_ne,
        zeroNeSucc,List.append_assoc,embedHom]

theorem phaseWord_section (n : ℕ) (i : Fin n) (z : Fin n → ℂ) :
    ∃ L R : List (Mat n), ∀ u, phaseWord n (update z i u) = L ++ phaseAt n i u :: R := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine ⟨[], (phaseWord n (Fin.tail z)).map (embedHom n), ?_⟩
      intro u
      simp [phaseWord,phaseAt,Fin.tail_update_zero]
    · obtain ⟨l,r,h⟩ := ih j (Fin.tail z)
      refine ⟨headPhase n (z 0) :: l.map (embedHom n),r.map (embedHom n),?_⟩
      intro u
      simp [phaseWord,phaseAt,Fin.tail_update_succ,h,Function.update_of_ne,zeroNeSucc,embedHom]

private theorem map_update {I A B : Type*} [DecidableEq I] (f : A → B) (x : I → A) (i : I) (a : A) :
    f ∘ update x i a = update (f ∘ x) i (f a) := by
  funext j
  by_cases h : j=i <;> simp [h,Function.comp_def,Function.update_of_ne]

/-- A complete physical layer factors with a fixed prefix and suffix when
either signed rotation coordinate is varied. -/
theorem layer_rotation_section {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (i : Fin n) :
    ∃ L R : List (Mat (n+1)), ∀ u v : ℝ,
      layerWord (update c i u) (update s i v) θ = L ++ rotationAt n i u v :: R := by
  obtain ⟨l,r,h⟩ := rotationWord_section n i (Complex.ofReal ∘ c) (Complex.ofReal ∘ s)
  refine ⟨phaseWord (n+1) (cis ∘ θ) ++ l,r,?_⟩
  intro u v
  change phaseWord (n+1) (cis ∘ θ) ++ rotationWord n (Complex.ofReal ∘ update c i u)
    (Complex.ofReal ∘ update s i v) = _
  rw [map_update,map_update,h,List.append_assoc]

theorem layer_phase_section {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∃ L R : List (Mat (n+1)), ∀ t : ℝ, layerWord c s (update θ i t) = L ++ phaseAt (n+1) i (cis t) :: R := by
  obtain ⟨l,r,h⟩ := phaseWord_section (n+1) i (cis ∘ θ)
  refine ⟨l,r ++ rotationWord n (Complex.ofReal ∘ c) (Complex.ofReal ∘ s),?_⟩
  intro t
  rw [layerWord,map_update,h,List.append_assoc]
  rfl

end QECC.ColumnLaw
