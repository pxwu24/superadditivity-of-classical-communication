import FiveQubit.FullPair
import FiveQubit.Communication
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The normalized Holevo supremum

The general tensor powers act on arbitrary density matrices, using the
Kronecker powers of the full one-use Kraus list. The first two terms of
the rate sequence use the explicitly indexed one-use and two-use models,
whose Kraus formulas are proved in ChannelEq and FullPair.
-/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace FiveQubit
open Gates

/-- Tensor product of a string of full five-qubit Kraus matrices. -/
def tensorK (n : ℕ) (z : Fin n → KrausIndex) :
    Matrix (Fin n → Output) (Fin n → Five) ℂ :=
  Matrix.of fun y x => ∏ i, combinedK (z i) (y i) (x i)

private theorem tensor_delta (n : ℕ) (x y : Fin n → Five) :
    (∏ i, (1 : Matrix Five Five ℂ) (x i) (y i)) =
      (1 : Matrix (Fin n → Five) (Fin n → Five) ℂ) x y := by
  by_cases h : x = y
  · subst y; simp
  · rw [Matrix.one_apply, ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

private theorem combined_entry (x y : Five) :
    (∑ p : KrausIndex, ∑ j : Output, star (combinedK p j x) * combinedK p j y) =
    (1 : Matrix Five Five ℂ) x y := by
  have h := congrArg (fun A : Matrix Five Five ℂ => A x y) combinedK_complete
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem tensorK_complete (n : ℕ) : ∑ z, (tensorK n z)ᴴ * tensorK n z = 1 := by
  ext x y
  rw [← tensor_delta]
  simp only [← combined_entry, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorK, Matrix.of_apply, star_prod]
  rw [Fintype.prod_sum (fun i : Fin n => fun p : KrausIndex =>
    ∑ j : Output, star (combinedK p j (x i)) * combinedK p j (y i))]
  apply sum_congr rfl
  intro z _
  rw [Fintype.prod_sum (fun i : Fin n => fun j : Output =>
    star (combinedK (z i) j (x i)) * combinedK (z i) j (y i))]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib]

/-- The input may be entangled across all n uses. -/
def tensorChannel (n : ℕ) (ρ : State (Fin n → Five)) : State (Fin n → Output) where
  mat := ∑ z, tensorK n z * ρ.mat * (tensorK n z)ᴴ
  psd := posSemidef_sum _ fun z _ => ρ.psd.mul_mul_conjTranspose_same (tensorK n z)
  tr_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (tensorK n _) ρ.mat]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, tensorK_complete, Matrix.one_mul, ρ.tr_one]

theorem normalized_tensor_bound (n : ℕ) (hn : 0 < n) :
    chi (tensorChannel n) / (n : ℝ) ≤ Real.log (Fintype.card Output) / Real.log 2 := by
  have h := chi_le (tensorChannel n) (State.mixed (Fin n → Five))
    (fun y => (tensorChannel n y).entropy_nonneg)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, sub_zero] at h
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
  exact h.trans_eq (by ring)

/-- Index k stands for k+1 independent uses. -/
def normalizedRate (χ₁ χ₂ : ℝ) : ℕ → ℝ
  | 0 => χ₁
  | 1 => χ₂ / 2
  | k+2 => chi (tensorChannel (k+3)) / ((k+3 : ℕ) : ℝ)

theorem rates_bounded (χ₁ χ₂ : ℝ) : BddAbove (Set.range (normalizedRate χ₁ χ₂)) := by
  refine ⟨max (max χ₁ (χ₂/2)) (Real.log (Fintype.card Output) / Real.log 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  match n with
  | 0 => exact (le_max_left _ _).trans (le_max_left _ _)
  | 1 => exact (le_max_right _ _).trans (le_max_left _ _)
  | k+2 => exact (normalized_tensor_bound (k+3) (by omega)).trans (le_max_right _ _)

def regularized (χ₁ χ₂ : ℝ) : ℝ := ⨆ n : ℕ, normalizedRate χ₁ χ₂ n

theorem pair_lower (χ₁ χ₂ : ℝ) : χ₂ / 2 ≤ regularized χ₁ χ₂ :=
  le_ciSup (rates_bounded χ₁ χ₂) 1

theorem single_lower (χ₁ χ₂ : ℝ) : χ₁ ≤ regularized χ₁ χ₂ :=
  le_ciSup (rates_bounded χ₁ χ₂) 0

end FiveQubit
