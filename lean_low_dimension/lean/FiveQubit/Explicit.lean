import FiveQubit.Fits
import FiveQubit.Symmetric

/-!
# Fixed-coordinate dual inequality for the specified channel

All matrices in the remaining existence claim except Q are explicit.
The proposition is an input to the final implication, not a theorem.
-/
open Matrix
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Tensor
open FiveQubit.Gates FiveQubit.Dual

abbrev H5 := Fin 118755
abbrev H4 := Fin 20475

/-- Eq. (24) in normalized multiset coordinates, including the PPT split. -/
theorem explicit_fits : Fits (splitCompressed W5 W4) (momentOperator W5) :=
  fits W5 W4 W5_isometry (fun x _ => W5_range x)

/-- The remaining analytic matrix inequality, Eq. (26) of the Letter. -/
def DualInequality : Prop :=
  ∃ Q : Matrix (Site × H4) (Site × H4) ℂ, Q.PosSemidef ∧
    ((2.04322 : ℝ) • (1 : Matrix H5 H5 ℂ) -
      (momentOperator W5 + Dual.adj (splitCompressed W5 W4) Q)).PosSemidef

theorem certificate_of_dual (d : DualInequality) : FiveQubit.Certificate := by
  obtain ⟨Q,hQ,hdual⟩ := d
  exact ⟨_, _, Q, explicit_fits, hQ, hdual⟩

theorem uniform_entropy (d : DualInequality) (ρ : State (Fin 32)) :
    0.80527 ≤ avgS (one ρ) := one_bound (certificate_of_dual d) ρ

end FiveQubit.Tensor
#print axioms FiveQubit.Tensor.explicit_fits
#print axioms FiveQubit.Tensor.uniform_entropy

