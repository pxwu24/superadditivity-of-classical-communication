import FiveQubit.CubicDefs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real.Lemmas

open Finset Real
noncomputable section
namespace FiveQubit.Simplex

/-- The quintic as a function of a probability list. -/
def moment {I : Type} [Fintype I] (p : I → ℝ) : ℝ :=
  let P := fun k : ℕ => ∑ i, p i ^ k
  (75787*P 2 - 127580*P 3 + 76641*P 4 + 58795*P 2^2 +
     29267*P 5 - 84425*P 2*P 3) / 10000

def score (p : Fin 5 → ℝ) : ℝ := (∑ i, negMulLog (p i)) + moment p

def feasible (p : Fin 5 → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma continuous_score : Continuous score := by
  unfold score moment
  dsimp
  fun_prop

lemma exists_minimum (p : Fin 5 → ℝ) (hp : feasible p) :
    ∃ q, feasible q ∧ ∀ r, feasible r → score q ≤ score r := by
  let s := {q : Fin 5 → ℝ | feasible q}
  have cl : IsClosed s := by
    have ha : IsClosed {q : Fin 5 → ℝ | ∀ i, 0 ≤ q i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hb : IsClosed {q : Fin 5 → ℝ | ∑ i, q i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact ha.inter hb
  have sub : s ⊆ Set.Icc (0 : Fin 5 → ℝ) 1 := by
    intro q hq
    exact ⟨hq.1, fun i =>
      (single_le_sum (f := q) (fun j _ => hq.1 j) (mem_univ i)).trans_eq hq.2⟩
  obtain ⟨q, hq, hm⟩ := (isCompact_Icc.of_isClosed_subset cl sub).exists_isMinOn
    (show s.Nonempty from ⟨p, hp⟩) continuous_score.continuousOn
  exact ⟨q, hq, fun _ hr => hm hr⟩

/-- Move any specified three distinct entries to the front. -/
lemma split_five {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ d e : Fin 5, ∀ f : Fin 5 → ℝ, ∑ t, f t = f i + f j + f k + f d + f e := by
  let s := (univ : Finset (Fin 5)).erase i
  let t := s.erase j
  have hj : j ∈ s := by simp [s,hij.symm]
  have hk : k ∈ t := by simp [t,s,hik.symm,hjk.symm]
  have hs : s.card = 4 := by simp [s]
  have ht : t.card = 3 := by rw [show t = s.erase j from rfl, card_erase_of_mem hj, hs]
  have ht' : (t.erase k).card = 2 := by rw [card_erase_of_mem hk, ht]
  obtain ⟨d,e,hde,hpair⟩ := card_eq_two.mp ht'
  refine ⟨d,e,fun f => ?_⟩
  have b : ∑ x ∈ s, f x = ∑ x ∈ t, f x + f j := (sum_erase_add _ f hj).symm
  have c : ∑ x ∈ t, f x = ∑ x ∈ t.erase k, f x + f k := (sum_erase_add _ f hk).symm
  have z : ∑ x, f x = ∑ x ∈ s, f x + f i := (sum_erase_add _ f (mem_univ i)).symm
  rw [z,b,c,hpair,sum_pair hde]
  ring

lemma score_split (p : Fin 5 → ℝ) {i j k d e : Fin 5}
    (hs : ∀ f : Fin 5 → ℝ, ∑ t, f t = f i + f j + f k + f d + f e) :
    score p = Cubic.obj (p i) (p j) (p k) (p d) (p e) := by
  unfold score moment
  dsimp
  simp only [hs]
  rfl

lemma tuple_score {a b c d e : ℝ} :
    score ![a,b,c,d,e] = Cubic.obj a b c d e := by
  apply score_split (i:=0) (j:=1) (k:=2) (d:=3) (e:=4)
  intro f
  simp [Fin.sum_univ_succ]
  ring

lemma tuple_feasible {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : a+b+c+d+e = 1) : feasible ![a,b,c,d,e] := by
  constructor
  · intro i
    fin_cases i <;> simp [ha.le,hb.le,hc.le,hd,he]
  · simp [Fin.sum_univ_succ]
    linarith

end FiveQubit.Simplex
