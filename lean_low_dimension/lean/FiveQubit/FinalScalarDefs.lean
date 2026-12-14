import FiveQubit.State

/-! The four power sums of the final Letter. -/
noncomputable section
namespace FiveQubit.Final

def moment {I : Type} [Fintype I] (p : I → ℝ) : ℝ :=
  let P := fun k : ℕ => ∑ i, p i ^ k
  (103384*P 2 - 182890*P 3 + 175592*P 4 - 65336*P 5) / 10000

end FiveQubit.Final
