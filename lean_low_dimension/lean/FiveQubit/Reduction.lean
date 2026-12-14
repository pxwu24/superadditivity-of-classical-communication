import FiveQubit.Orbit
import FiveQubit.TwirlPair
import FiveQubit.Physical

/-! The entropy shift and the relation between the two optimizations.
All infima and suprema here range over the full sets of input density
matrices and finite ensembles. This derivation does not require the SDP. -/

namespace FiveQubit
open Gates Real Matrix Finset
noncomputable section

def s₁ : ℝ := sInf (Set.range fun ρ => avgS (single ρ))
def s₂ : ℝ := sInf (Set.range fun ρ => avgS (pair ρ))

theorem avgS_nonnegative {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
    (s : T → State I) : 0 ≤ avgS s :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun i _ => State.entropy_nonneg _))

theorem min_eq_one : minOutput phi = log 6 + s₁ := by
  apply shifted_inf (State.mixed _) restrict32 restrict32_onto phi
    (fun y => avgS (single y)) (fun _ => avgS_nonnegative _) (log 6)
  intro x
  change (State.flagged (single (restrict32 x))).entropy = _
  rw [State.entropy_flagged, avgS, mean, show (Fintype.card Gates.Flag : ℝ) = 6 from
    by simp [Gates.Flag, ZMod.card]]

theorem min_eq_two : minOutput phi₂ = 2 * log 6 + s₂ := by
  have h : Function.Surjective reset₂ := fun ρ => ⟨encode₂ ρ, reset₂_encode₂ ρ⟩
  apply shifted_inf (State.mixed _) reset₂ h phi₂
    (fun y => avgS (pair y)) (fun _ => avgS_nonnegative _) (2 * log 6)
  intro x
  change (State.flagged (pair (reset₂ x))).entropy = _
  rw [State.entropy_flagged, avgS, mean,
    show (Fintype.card (Gates.Flag × Gates.Flag) : ℝ) = 6 * 6 from
      by norm_num [Fintype.card_prod, Gates.Flag, ZMod.card],
    log_mul (by norm_num) (by norm_num)]
  ring

theorem chi_eq_one : chi phi = (log 5 - s₁) / log 2 := by
  rw [chi_of_orbit _ (State.mixed _) Twirl.orbit, min_eq_one]
  have hc : (Fintype.card Output : ℝ) = 6 * 5 :=
    by norm_num [Output,Fintype.card_prod,Gates.Flag,F,ZMod.card]
  rw [hc, log_mul (by norm_num) (by norm_num)]
  ring

theorem chi_eq_two : chi phi₂ = (2 * log 5 - s₂) / log 2 := by
  rw [chi_of_orbit _ (State.mixed _) Twirl.orbit₂, min_eq_two]
  have hc : (Fintype.card ((Gates.Flag × Gates.Flag) × Site) : ℝ) = (6 * 6) * (5 * 5) :=
    by norm_num [Site,Fintype.card_prod,Gates.Flag,F,ZMod.card]
  rw [hc, log_mul (by norm_num) (by norm_num), log_mul (by norm_num : (6:ℝ) ≠ 0)
    (by norm_num : (6:ℝ) ≠ 0), log_mul (by norm_num : (5:ℝ) ≠ 0)
    (by norm_num : (5:ℝ) ≠ 0)]
  ring

/-- This equality between the two violations holds without the SDP.
Consequently there is just one numerical separation to prove. -/
theorem gap_identity :
    chi phi₂ - 2 * chi phi = (2 * minOutput phi - minOutput phi₂) / log 2 := by
  rw [chi_eq_one, chi_eq_two, min_eq_one, min_eq_two]
  ring

theorem gap_equivalence :
    2 * chi phi < chi phi₂ ↔ minOutput phi₂ < 2 * minOutput phi := by
  rw [← sub_pos, gap_identity, div_pos_iff_of_pos_right
    (Real.log_pos (by norm_num : (1:ℝ) < 2)), sub_pos]

theorem s₂_upper : s₂ ≤ log 5 := by
  have h := min_two
  rw [min_eq_two] at h
  exact le_of_add_le_add_left h

theorem s₁_lower (h : Certificate) : 0.80527 ≤ s₁ := by
  have hb := min_one h
  rw [min_eq_one] at hb
  exact le_of_add_le_add_left hb

/-- Every pure-state estimate on the active input is valid on the closed
optimization domain. This and the converse give the pure-state reduction
without reference to a particular numerical optimizer. -/
theorem le_s₁_iff (c : ℝ) : c ≤ s₁ ↔
    ∀ (x : Site → ℂ) (hx : (Dual.projector x).trace = 1),
      c ≤ avgS (single (vectorState x hx)) := by
  have hb : BddBelow (Set.range fun ρ => avgS (single ρ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ,rfl⟩
    exact avgS_nonnegative _
  constructor
  · intro h x hx
    exact h.trans (csInf_le hb ⟨vectorState x hx,rfl⟩)
  · intro h
    refine le_csInf ⟨_,Set.mem_range_self (State.mixed _)⟩ ?_
    rintro _ ⟨ρ,rfl⟩
    exact pure_suffices h _

end
end FiveQubit
#print axioms FiveQubit.min_eq_one
#print axioms FiveQubit.chi_eq_one
#print axioms FiveQubit.min_eq_two
#print axioms FiveQubit.le_s₁_iff
#print axioms FiveQubit.gap_identity
#print axioms FiveQubit.gap_equivalence
