import FiveQubit.FinalGateCoding
import FiveQubit.FinalGateRate

/-! A decoder may select any consistent codeword. Its mean probability of
error is bounded by the ambiguity probability. We obtain a sequence of
deterministic codes, one for each block length, and both asymptotic limits. -/
noncomputable section
namespace FiveQubit.FinalGate.Coding
open Geometry Filter

variable {N : ℕ} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D]

def decode (C : Code N M) (d : Record N) (s : Fin N → F) : Option M :=
  if h : ∃ j, symbols d (C j) = s then some h.choose else none

def missed (C : Code N M) (i : M) (d : Record N) : ℝ :=
  if decode C d (symbols d (C i)) = some i then 0 else 1

theorem missed_le (C : Code N M) (i : M) (d : Record N) :
    missed C i d ≤ ambiguity C i d := by
  have h : ∃ j, symbols d (C j) = symbols d (C i) := ⟨i,rfl⟩
  unfold missed decode
  rw [dite_eq_left h]
  by_cases hj : h.choose = i
  · rw [hj,ite_eq_left rfl]
    unfold ambiguity
    split <;> norm_num
  · rw [ite_eq_right (mt Option.some.inj hj)]
    have he : ∃ j, i ≠ j ∧ symbols d (C j) = symbols d (C i) :=
      ⟨h.choose,Ne.symm hj,h.choose_spec⟩
    rw [ambiguity,ite_eq_left he]

def errorProb (directions : D → Record N) (C : Code N M) : ℝ :=
  mean (fun i => mean (fun r => missed C i (directions r)))

theorem errorProb_bound (directions : D → Record N) (C : Code N M) :
    0 ≤ errorProb directions C ∧ errorProb directions C ≤ error directions C := by
  constructor
  · have h (i : M) (r : D) : 0 ≤ missed C i (directions r) := by
      unfold missed
      split <;> norm_num
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => h i r))
  · exact mean_mono (fun i => mean_mono (fun r => missed_le C i (directions r)))

abbrev Flags (n : ℕ) := Fin n → Flag × Flag

def directions {n : ℕ} (z : Flags n) (t : Fin n) := dir (z t).1 (z t).2

theorem reliable {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ C : (n : ℕ) → Code n (Fin (messages ε n)),
      Tendsto (fun n => errorProb directions (C n)) atTop (nhds 0) ∧
      Tendsto (rate ε) atTop (nhds (target ε)) := by
  have h (n : ℕ) : ∃ C : Code n (Fin (messages ε n)),
      errorProb directions C ≤ ((messages ε n - 1 : ℕ) : ℝ) * (5^n : ℝ)⁻¹ := by
    let _ : NeZero (messages ε n) := ⟨(messages_pos h1 n).ne'⟩
    obtain ⟨C,hC⟩ := good_code (M := Fin (messages ε n)) (@directions n)
    rw [Fintype.card_fin] at hC
    exact ⟨C,(errorProb_bound directions C).2.trans hC⟩
  choose C hC using h
  refine ⟨C,?_, rate_limit h1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (error_limit h0)
    (fun n => (errorProb_bound directions (C n)).1) hC

end FiveQubit.FinalGate.Coding
