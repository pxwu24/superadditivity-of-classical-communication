module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Shor's extension on classical-label inputs, represented as normalized
conditional states and their probabilities. The entropy laws and the
depolarizing twirl are explicit hypotheses. No minimizer is required. -/
namespace QECShor
open Finset

structure Probability (ι : Type) [Fintype ι] where
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

noncomputable def uniform (ι : Type) [Fintype ι] [Nonempty ι] : Probability ι where
  p := fun _ => (Fintype.card ι : ℝ)⁻¹
  nonneg := fun _ => by positivity
  total := by simp [Fintype.card_ne_zero]

def atLabel {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) : Probability ι where
  p := fun j => if j = i then 1 else 0
  nonneg := fun _ => by split <;> norm_num
  total := by simp

theorem Probability.lower {ι : Type} [Fintype ι] (w : Probability ι) (v : ι → ℝ) (a : ℝ)
    (h : ∀ i, a ≤ v i) : a ≤ ∑ i, w.p i * v i := by
  calc a = (∑ i, w.p i) * a := by rw [w.total, one_mul]
       _ = ∑ i, w.p i * a := Finset.sum_mul ..
       _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

/-- An ensemble of outputs of a map on states, with an arbitrary finite alphabet. -/
structure Signals (X : Type) where
  label : Type
  finite : Fintype label
  w : @Probability label finite
  states : label → X

attribute [instance] Signals.finite

abbrev Mix (Y : Type) := {ι : Type} → [Fintype ι] → Probability ι → (ι → Y) → Y

noncomputable def information {X Y : Type} (S : Y → ℝ) (mix : Mix Y)
    (F : X → Y) (e : Signals X) : ℝ :=
  S (mix e.w (F ∘ e.states)) - ∑ i, e.w.p i * S (F (e.states i))

noncomputable def chi {X Y : Type} (S : Y → ℝ) (mix : Mix Y) (F : X → Y) : ℝ :=
  sSup (Set.range (information S @mix F))

structure Flagged (Z X : Type) [Fintype Z] where
  weights : Probability Z
  conditional : Z → X

def extension {X Y Z : Type} [Fintype Z] (mix : Mix Y) (U : Z → Y → Y) (F : X → Y)
    (a : Flagged Z X) : Y := mix a.weights (fun z => U z (F (a.conditional z)))

/-- The optimized Holevo information equals log N minus the infimal output
entropy whenever the rotations preserve entropy and their uniform orbit
has maximal entropy. These assumptions hold for a depolarizing twirl. -/
theorem extension_chi {X Y Z : Type} [Nonempty X] [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (S : Y → ℝ) (mix : Mix Y) (U : Z → Y → Y) (F : X → Y) (logN : ℝ)
    (nonneg : ∀ y, 0 ≤ S y) (maximal : ∀ y, S y ≤ logN)
    (concave : ∀ {ι : Type} [Fintype ι] (w : Probability ι) (y : ι → Y),
      ∑ i, w.p i * S (y i) ≤ S (mix w y))
    (pureLabel : ∀ (z : Z) (y : Z → Y), mix (atLabel z) y = y z)
    (invariant : ∀ z y, S (U z y) = S y)
    (twirl : ∀ y, S (mix (uniform Z) (fun z => U z y)) = logN) :
    chi S @mix (extension @mix U F) = logN - sInf (Set.range (S ∘ F)) := by
  let A := Set.range (S ∘ F)
  let E := extension @mix U F
  let I := information S @mix E
  have hb : BddBelow A := ⟨0, fun _ ⟨x, hx⟩ => hx ▸ nonneg (F x)⟩
  have hlo (x : X) : sInf A ≤ S (F x) := csInf_le hb ⟨x, rfl⟩
  have hext (a : Flagged Z X) : sInf A ≤ S (E a) := by
    apply le_trans (a.weights.lower (fun z => S (U z (F (a.conditional z)))) (sInf A) ?_)
    · exact concave a.weights _
    · intro z
      rw [invariant]
      exact hlo _
  have hu (e : Signals (Flagged Z X)) : I e ≤ logN - sInf A := by
    exact sub_le_sub (maximal _) (e.w.lower _ _ (fun i => hext (e.states i)))
  have hbounded : BddAbove (Set.range I) := ⟨_, fun _ ⟨e, he⟩ => he ▸ hu e⟩
  let orbit (x : X) : Signals (Flagged Z X) :=
    ⟨Z, inferInstance, uniform Z, fun z => ⟨atLabel z, fun _ => x⟩⟩
  have hout (x : X) (z : Z) : E ((orbit x).states z) = U z (F x) := pureLabel _ _
  have hchi (x : X) : logN - S (F x) ≤ sSup (Set.range I) := by
    have h := le_csSup hbounded (Set.mem_range_self (orbit x))
    change I (orbit x) ≤ _ at h
    have hav : E ∘ (orbit x).states = fun z => U z (F x) := funext (hout x)
    change S (mix (uniform Z) (E ∘ (orbit x).states)) -
      ∑ z, (uniform Z).p z * S (E ((orbit x).states z)) ≤ _ at h
    simp_rw [hav, hout, invariant, twirl, ← Finset.sum_mul, (uniform Z).total, one_mul] at h
    exact h
  change sSup (Set.range I) = logN - sInf A
  apply le_antisymm
  · exact csSup_le ⟨_, Set.mem_range_self (orbit (Classical.choice ‹Nonempty X›))⟩
      (fun _ ⟨e, he⟩ => he ▸ hu e)
  · have hinf : logN - sSup (Set.range I) ≤ sInf A := by
      apply le_csInf (Set.range_nonempty (S ∘ F))
      intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact sub_le_comm.mp (hchi x)
    linarith

#print axioms extension_chi
end QECShor
