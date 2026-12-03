import EntryEvaluation

/-! Physical one-gate sections of an entry polynomial. A gate occurring
in a word has a fixed prefix and suffix. The formulas include the conjugate
entries, independently accumulated over all matrix and error labels. -/
namespace QECC.Construction
open Matrix MvPolynomial Finset
open scoped Matrix BigOperators
noncomputable section

abbrev LocalP := MvPolynomial Bool ℂ

def planePoly {D : Type*} [DecidableEq D] (i j : D) : Matrix D D LocalP :=
  fun u v =>
    if u=i ∧ v=i ∨ u=j ∧ v=j then X false
    else if u=i ∧ v=j then C (-1:ℂ) * X true
    else if u=j ∧ v=i then X true
    else if u=v then 1 else 0

def phasePoly {D : Type*} [DecidableEq D] (i : D) (conj : Bool) : Matrix D D LocalP :=
  fun u v => if u=v then (if u=i then X conj else 1) else 0

theorem plane_affine {D : Type*} [DecidableEq D] (i j u v : D) :
    (planePoly i j u v).totalDegree ≤ 1 := by
  unfold planePoly
  split_ifs
  · simp
  · exact (totalDegree_mul ..).trans (by rw [totalDegree_C,totalDegree_X])
  · simp
  · simp
  · simp

theorem phase_affine {D : Type*} [DecidableEq D] (i u v : D) (b : Bool) :
    (phasePoly i b u v).totalDegree ≤ 1 := by
  unfold phasePoly
  split_ifs <;> simp

def gateWord {D : Type*} [Fintype D] [DecidableEq D]
    (pre post : List (Matrix D D ℂ)) (g : Matrix D D ℂ) := (pre ++ g :: post).prod

theorem gateWord_factor {D : Type*} [Fintype D] [DecidableEq D]
    (pre post : List (Matrix D D ℂ)) (g : Matrix D D ℂ) :
    gateWord pre post g = pre.prod * g * post.prod := by simp [gateWord,mul_assoc]

def sandwich {D : Type*} [Fintype D] (L R : Matrix D D ℂ) (g : Matrix D D LocalP) :=
  L.map (C : ℂ →+* LocalP) * g * R.map (C : ℂ →+* LocalP)

theorem eval_sandwich {D : Type*} [Fintype D] (L R : Matrix D D ℂ) (g : Matrix D D LocalP)
    (z : Bool → ℂ) (u v : D) :
    eval z (sandwich L R g u v) = (L * g.map (eval z) * R) u v := by
  simp [sandwich, Matrix.mul_apply, Matrix.map_apply]

variable {A I D : Type*} [Fintype A] [Fintype I] [Fintype D] [DecidableEq A] [DecidableEq I]
  [DecidableEq D]

/-- Fix three matrices for every entry array: all other gates, and the
two sides of the selected gate. The Boolean index chooses a matrix or its
entrywise conjugate. -/
def gateEntries (a₀ : A) (i₀ : I) (fixed : EntryVar A I D → ℂ)
    (L R : Bool → Matrix D D ℂ) (g : Bool → Matrix D D LocalP) : EntryVar A I D → LocalP :=
  fun x => if x.1=a₀ ∧ x.2.1=i₀ then sandwich (L x.2.2.2.2) (R x.2.2.2.2) (g x.2.2.2.2)
    x.2.2.1 x.2.2.2.1 else C (fixed x)

theorem gate_entries_affine (a₀ : A) (i₀ : I) (fixed : EntryVar A I D → ℂ)
    (L R : Bool → Matrix D D ℂ) (g : Bool → Matrix D D LocalP)
    (hg : ∀ c u v, (g c u v).totalDegree ≤ 1) (x : EntryVar A I D) :
    (gateEntries a₀ i₀ fixed L R g x).totalDegree ≤ 1 := by
  unfold gateEntries
  split
  · exact circuit_one_gate_degree _ _ _ (hg _) _ _
  · simp

theorem circuit_section (p : MvPolynomial (EntryVar A I D) ℂ) (a₀ : A) (i₀ : I)
    (fixed : EntryVar A I D → ℂ) (L R : Bool → Matrix D D ℂ) (g : Bool → Matrix D D LocalP)
    (hg : ∀ c u v, (g c u v).totalDegree ≤ 1) :
    ∃ q : LocalP, q.totalDegree ≤ p.totalDegree ∧ ∀ z : Bool → ℂ,
      eval z q = eval (fun x : EntryVar A I D =>
        if x.1=a₀ ∧ x.2.1=i₀ then
          (L x.2.2.2.2 * (g x.2.2.2.2).map (eval z) * R x.2.2.2.2) x.2.2.1 x.2.2.2.1
        else fixed x) p := by
  let sub := gateEntries a₀ i₀ fixed L R g
  refine ⟨p.eval₂ C sub, affine_substitution_degree p sub (gate_entries_affine _ _ _ _ _ _ hg), ?_⟩
  intro z
  rw [← eval_assoc]
  apply congrArg (fun vals : EntryVar A I D → ℂ => eval vals p)
  funext x
  dsimp [sub,gateEntries,Function.comp_def]
  split <;> simp [eval_sandwich]

#print axioms circuit_section
end
end QECC.Construction
