module
public import Pauli
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
@[expose] public section

namespace QECHaarTrace
open MeasureTheory Matrix Finset QECPauli
open scoped BigOperators Matrix
noncomputable section

abbrev Mat (b : ℕ) := Matrix (Bits b) (Bits b) ℂ
abbrev GroupU (b : ℕ) := unitary (Mat b)

def moment {b : ℕ} (A : Mat b) := A.trace * star A.trace

/-- The central symmetry U ↦ −U makes the mean trace zero. -/
theorem haar_trace_first (b : ℕ) [MeasurableSpace (GroupU b)] [MeasurableMul (GroupU b)]
    (μ : Measure (GroupU b)) [μ.IsMulLeftInvariant] :
    (∫ A : GroupU b, (A : Mat b).trace ∂μ) = 0 := by
  let negId : GroupU b := ⟨-(1 : Mat b), by constructor <;> simp⟩
  have h := integral_mul_left_eq_self (μ:=μ) (fun A : GroupU b => (A : Mat b).trace) negId
  have ht (A : GroupU b) : ((negId * A : GroupU b) : Mat b).trace = -(A : Mat b).trace := by
    change (-(1 : Mat b) * (A : Mat b)).trace = _
    simp
  simp_rw [ht, integral_neg] at h
  exact neg_eq_self.mp h

private theorem expand {b : ℕ} (A : Mat b) :
    moment A = ∑ i : Bits b, ∑ j : Bits b, (A * (Matrix.single i j (1:ℂ) : Mat b) * Aᴴ : Mat b) i j := by
  have entry (i j : Bits b) : (A * (Matrix.single i j (1:ℂ) : Mat b) * Aᴴ : Mat b) i j =
      A i i * star (A j j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne (1:ℂ) i j i k hk A, zero_mul]
    · simp
  simp only [entry, moment, Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Summing the squared traces over all left Pauli translates of a unitary
gives the number of Pauli matrices. -/
theorem pauli_trace_square {b : ℕ} (A : GroupU b) :
    (∑ u, ∑ v, moment (pauli u v * (A : Mat b))) = (2:ℂ)^b * 2^b := by
  have rearrange (u v : Bits b) (i j : Bits b) :
      (pauli u v * (A : Mat b) * Matrix.single i j 1 * (pauli u v * (A : Mat b))ᴴ) =
      pauli u v * ((A : Mat b) * Matrix.single i j 1 * (A : Mat b)ᴴ) * (pauli u v)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have entry (i j : Bits b) :
      (∑ u : Bits b, ∑ v : Bits b, (pauli u v * ((A : Mat b) * (Matrix.single i j (1:ℂ) : Mat b) * (A : Mat b)ᴴ) *
        (pauli u v)ᴴ : Mat b) i j) = if i=j then (2:ℂ)^b else 0 := by
    have h := congrArg (fun B : Mat b => B i j) (twirl ((A : Mat b) * Matrix.single i j 1 * (A : Mat b)ᴴ))
    have ht : ((A : Mat b) * Matrix.single i j 1 * (A : Mat b)ᴴ).trace = (Matrix.single i j (1:ℂ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]
    by_cases e : i=j
    · subst j
      simpa [ht, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] using h
    · simpa [ht, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, e] using h
  simp_rw [expand, rearrange]
  have commute (f : Bits b → Bits b → Bits b → ℂ) :
      (∑ v, ∑ i, ∑ j, f v i j) = ∑ i, ∑ j, ∑ v, f v i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  conv_lhs => arg 2; ext u; rw [commute]
  rw [commute]
  simp_rw [entry]
  simp [Bits, Fintype.card_pi]

/-- Left invariance and normalization determine the second moment of the trace.
The integral is written in complex form, as tr(U) times its conjugate. -/
theorem haar_trace_second (b : ℕ) [MeasurableSpace (GroupU b)] [MeasurableMul (GroupU b)]
    (μ : Measure (GroupU b)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hi : Integrable (fun A : GroupU b => moment (A : Mat b)) μ) :
    (∫ A : GroupU b, moment (A : Mat b) ∂μ) = 1 := by
  let f := fun A : GroupU b => moment (A : Mat b)
  let P := fun u v : Bits b => (⟨pauli u v, pauli_unitary u v⟩ : GroupU b)
  have hi' (u v) : Integrable (fun A => f (P u v * A)) μ := hi.comp_mul_left (P u v)
  have h := (show (∫ A, ∑ u, ∑ v, f (P u v * A) ∂μ) = (2:ℂ)^b*2^b by
    simp_rw [show ∀ A, (∑ u, ∑ v, f (P u v * A)) = (2:ℂ)^b*2^b from pauli_trace_square]
    simp)
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi' u v)] at h
  simp_rw [integral_finsetSum _ (fun v _ => hi' _ v), integral_mul_left_eq_self] at h
  simp [Bits, Fintype.card_pi, nsmul_eq_mul] at h
  have hp : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have h' : (2:ℂ)^b * ((2:ℂ)^b * ∫ A, f A ∂μ) = 2^b * 2^b := by
    simpa [f, mul_assoc] using h
  have h'' := mul_left_cancel₀ hp h'
  apply mul_left_cancel₀ hp
  simpa [f] using h''

#print axioms haar_trace_second

/-- The actual Haar trace moments on the Borel unitary group in qubit
dimension. Boundedness of each unitary matrix entry gives integrability. -/
theorem haar_trace_moments (b : ℕ) [MeasurableSpace (GroupU b)] [BorelSpace (GroupU b)]
    [MeasurableMul (GroupU b)] (μ : Measure (GroupU b)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    (∫ A : GroupU b, (A : Mat b).trace ∂μ) = 0 ∧
    (∫ A : GroupU b, moment (A : Mat b) ∂μ) = 1 := by
  refine ⟨haar_trace_first b μ, haar_trace_second b μ ?_⟩
  have ct : Continuous (fun A : GroupU b => (A : Mat b).trace) :=
    continuous_subtype_val.matrix_trace
  have bound (A : GroupU b) : ‖(A : Mat b).trace‖ ≤ (2:ℝ)^b := by
    calc _ ≤ ∑ i, ‖(A : Mat b) i i‖ := norm_sum_le _ _
         _ ≤ ∑ _i : Bits b, (1:ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary A.property i i
         _ = _ := by simp [Bits, Fintype.card_pi]
  apply (integrable_const ((2:ℝ)^b * 2^b)).mono' (ct.mul ct.star).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro A
  simpa [moment, norm_mul] using mul_self_le_mul_self (norm_nonneg _) (bound A)

#print axioms haar_trace_moments
end
end QECHaarTrace
