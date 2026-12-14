import FiveQubit.FinalTheorem
import FiveQubit.FinalFoldLetter
import FiveQubit.FinalFoldPure

/-!
# Statement in the manuscript's flag order

For n ≥ 3 the output flags are ordered by the equivalent enumeration in
Fold.tensorChannel. For n = 1,2 we explicitly use the order J^0,...,J^5.
-/
namespace FiveQubit.Manuscript
open Real FinalCertificate
noncomputable section

def normalizedRate : ℕ → ℝ
  | 0 => chi FinalGate.phi
  | 1 => chi FinalGate.phi₂ / 2
  | k+2 => chi (Fold.tensorChannel (k+3)) / ((k+3 : ℕ) : ℝ)

def C : ℝ := ⨆ n : ℕ, normalizedRate n

theorem C_eq : C = Fold.capacity := by
  have e : normalizedRate = Fold.normalizedRate := by
    funext n
    match n with
    | 0 => exact FinalGate.chi_one
    | 1 => simp only [normalizedRate,Fold.normalizedRate,FinalGate.chi_two]
    | k+2 => rfl
  rw [C,e]
  rfl

theorem two_copy :
    minOutput FinalGate.phi₂ ≤ 2 * log 6 + log 5 ∧
    log 5 / log 2 ≤ chi FinalGate.phi₂ ∧
    log 5 / log 2 / 2 ≤ C := by
  rw [FinalGate.min_two,FinalGate.chi_two,C_eq,Fold.min_two_eq,Fold.chi_two_eq,min_eq_two]
  exact ⟨add_le_add_right s₂_upper _, FiveQubit.chi_two, Letter.pair.2.2⟩

/-- Minimum output entropies are in nats. Holevo quantities and the
regularized capacity are in bits. -/
def TheoremOne : Prop :=
  2 * minOutput FinalGate.phi - minOutput FinalGate.phi₂ =
    (chi FinalGate.phi₂ - 2 * chi FinalGate.phi) * log 2 ∧
  0.001140 < 2 * minOutput FinalGate.phi - minOutput FinalGate.phi₂ ∧
  0.001644 < chi FinalGate.phi₂ - 2 * chi FinalGate.phi ∧
  chi FinalGate.phi < 1.160142 ∧
  1.160142 < log 5 / log 2 / 2 ∧
  log 5 / log 2 / 2 ≤ C ∧
  0.000822 < C - chi FinalGate.phi

theorem main (h : SDPBound) : TheoremOne := by
  rw [TheoremOne,FinalGate.min_one,FinalGate.min_two,FinalGate.chi_one,FinalGate.chi_two,C_eq]
  exact (Letter.main h).2.2

theorem from_dual_witness (h : Final.DualInequality) : TheoremOne :=
  main (from_dual h)

theorem from_sector_checks {d : Data} (h : Checks d) : TheoremOne :=
  from_dual_witness (certify h)

end
end FiveQubit.Manuscript
#print axioms FiveQubit.Manuscript.two_copy
#print axioms FiveQubit.Manuscript.main
#print axioms FiveQubit.Manuscript.from_sector_checks
