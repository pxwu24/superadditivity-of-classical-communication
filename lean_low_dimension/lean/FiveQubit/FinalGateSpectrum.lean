import FiveQubit.FinalGateWeyl
import FiveQubit.FinalPairBasis

/-! Explicit unitary diagonalization and simplicity of the five eigenvalues. -/
noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset ZMod AddChar
open FiveQubit.FinalPair (basis symbol basis_isometry read_basis)
open scoped Matrix

theorem W_eigenbasis (v w : F) :
    W v w * basis v w = basis v w * diagonal (fun k => stdAddChar (symbol v w k)) := by
  have he : W v w = Local.D (v,2*w) 1 := by
    unfold W Local.D
    simp only [one_mul,show ∀ w : F, 3*(2*w) = w by decide +kernel]
  apply Matrix.ext
  intro y k
  rw [he,read_basis,Matrix.mul_diagonal,mul_comm]

theorem W_spectrum (v w : F) (h : (v,w) ≠ (0,0)) :
    (basis v w)ᴴ * basis v w = 1 ∧
    (basis v w)ᴴ * W v w * basis v w = diagonal (fun k => stdAddChar (symbol v w k)) ∧
    Function.Bijective (symbol v w) ∧
    Function.Injective (fun k => stdAddChar (symbol v w k)) := by
  have hi : Function.Injective (symbol v w) := by
    have a : ∀ v w : F, (v,w) ≠ (0,0) → ∀ k l : F,
        symbol v w k = symbol v w l → k = l := by decide +kernel
    exact fun {k l} => a v w h k l
  refine ⟨basis_isometry _ _,?_,hi.bijective_of_finite,injective_stdAddChar.comp hi⟩
  rw [Matrix.mul_assoc,W_eigenbasis,← Matrix.mul_assoc,basis_isometry,Matrix.one_mul]

end FiveQubit.FinalGate
