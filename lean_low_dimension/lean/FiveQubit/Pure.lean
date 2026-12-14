import FiveQubit.State

/-! Spectral decomposition of a finite quantum state as a convex
combination of normalized pure projectors. The weights are nonnegative
and sum to one by State.eig_nonneg and State.eig_sum. -/

open Matrix
open scoped ComplexOrder

namespace FiveQubit.State

theorem decomposition {I : Type} [Fintype I] [DecidableEq I] (ρ : State I) :
    ∃ (v : I → I → ℂ),
      (∀ j, (Matrix.vecMulVec (v j) (star (v j))).trace = 1) ∧
      ρ.mat = ∑ j, ρ.eig j • Matrix.vecMulVec (v j) (star (v j)) := by
  let U := ρ.psd.isHermitian.eigenvectorUnitary
  refine ⟨fun j i => U i j, ?_, ?_⟩
  · intro j
    have h : star (U : Matrix I I ℂ) * (U : Matrix I I ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    have he := congrArg (fun M : Matrix I I ℂ => M j j) h
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq] at he
    exact he
  · refine ρ.psd.isHermitian.spectral_theorem.trans ?_
    change (U : Matrix I I ℂ) * diagonal (fun i => (ρ.eig i : ℂ)) *
      star (U : Matrix I I ℂ) = _
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul]
    ring

end FiveQubit.State

