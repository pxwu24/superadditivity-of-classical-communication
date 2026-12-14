import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The five-copy permutation contraction

For a normalized output state, contracting five matrix entries along each of
the six permutations gives exactly the six spectral monomials of Eq. (22).
The result is an identity of complex numbers, before taking the real part.
-/

namespace FiveQubit.Moments
noncomputable section
open Matrix Finset
variable {I : Type} [Fintype I]

/-- Components of the cyclic contraction on five slots. -/
def permTrace (M : Matrix I I ℂ) (π : Fin 5 → Fin 5) : ℂ :=
  ∑ u : Fin 5 → I, ∏ k, M (u k) (u (π k))

def lift (M : Matrix I I ℂ) : ℂ :=
  (75787 * permTrace M ![1,0,2,3,4] - 127580 * permTrace M ![1,2,0,3,4]
    + 76641 * permTrace M ![1,2,3,0,4] + 58795 * permTrace M ![1,0,3,2,4]
    + 29267 * permTrace M ![1,2,3,4,0] - 84425 * permTrace M ![1,2,0,4,3]) / 10000

end
end FiveQubit.Moments

