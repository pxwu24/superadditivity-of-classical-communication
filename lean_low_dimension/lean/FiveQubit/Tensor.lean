import FiveQubit.Dual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor coordinates for the quintic lift

Keeping retained and discarded indices in separate tuples makes
the action of a permutation of the retained factors explicit.
-/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace FiveQubit.Tensor

open FiveQubit.Dual

variable {I B E H : Type}

/-- Coordinates of the n-fold power of a vector. -/
def power (n : ℕ) (x : I → ℂ) (i : Fin n → I) : ℂ := ∏ k, x (i k)

/-- Factor out the first copy. -/
theorem power_cons (n : ℕ) (x : I → ℂ) (i : I) (u : Fin n → I) :
    power (n+1) x (Fin.cons i u) = x i * power n x u := by
  simp only [power, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

variable [Fintype I]

/-- Norm squared of a repeated vector as a projector trace. -/
theorem power_trace (n : ℕ) (x : I → ℂ) :
    (projector (power n x)).trace = (projector x).trace ^ n := by
  simp only [projector, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, power]
  rw [← show (∏ _ : Fin n, ∑ i, x i * star (x i)) = (∑ i, x i * star (x i)) ^ n by simp]
  rw [Fintype.prod_sum (fun _ : Fin n => fun i : I => x i * star (x i))]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib, star_prod]

theorem power_normalized (n : ℕ) {x : I → ℂ} (h : (projector x).trace = 1) :
    (projector (power n x)).trace = 1 := by rw [power_trace, h, one_pow]

/-- Separate the first position of the columns of W. -/
def split (W : Matrix (Fin 5 → I) H ℂ) : Matrix (I × (Fin 4 → I)) H ℂ :=
  Matrix.of fun r j => W (Fin.cons r.1 r.2) j

variable [Fintype H]

omit [Fintype I] in
theorem split_power {W : Matrix (Fin 5 → I) H ℂ} {v : H → ℂ} {x : I → ℂ}
    (h : W *ᵥ v = power 5 x) :
    split W *ᵥ v = tensor x (power 4 x) := by
  funext r
  exact (congrFun h (Fin.cons r.1 r.2)).trans (power_cons 4 x r.1 r.2)

omit [Fintype I] in
/-- Conjugating a rank-one projector pushes forward its vector. -/
theorem project_push (W : Matrix I H ℂ) (v : H → ℂ) :
    W * projector v * Wᴴ = projector (W *ᵥ v) := by
  unfold projector
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem pull_trace (W : Matrix I H ℂ) (A : Matrix I I ℂ) (v : H → ℂ) :
    (Wᴴ * A * W * projector v).trace = (A * projector (W *ᵥ v)).trace := by
  rw [← project_push, Matrix.trace_mul_cycle' A (W * projector v) Wᴴ]
  simp only [Matrix.mul_assoc]

theorem compressed_trace [DecidableEq H] {W : Matrix (Fin 5 → I) H ℂ} {v : H → ℂ} {x : I → ℂ}
    (hW : Wᴴ * W = 1) (h : W *ᵥ v = power 5 x) (hx : (projector x).trace = 1) :
    (projector v).trace = 1 := by
  classical
  have ht := pull_trace W 1 v
  rw [Matrix.mul_one, hW, Matrix.one_mul, Matrix.one_mul, h, power_normalized 5 hx] at ht
  exact ht

/-- The action of five applications of a gate U, with all retained
indices listed first and all environment indices listed last. -/
def act (U : Matrix (B × E) I ℂ) :
    Matrix ((Fin 5 → B) × (Fin 5 → E)) (Fin 5 → I) ℂ :=
  Matrix.of fun r c => ∏ k, U (r.1 k, r.2 k) (c k)

theorem act_power (U : Matrix (B × E) I ℂ) (x : I → ℂ)
    (r : (Fin 5 → B) × (Fin 5 → E)) :
    (act U *ᵥ power 5 x) r = ∏ k, (U *ᵥ x) (r.1 k, r.2 k) := by
  simp only [Matrix.mulVec, dotProduct, act, of_apply, power]
  rw [Fintype.prod_sum (fun k : Fin 5 => fun i : I => U (r.1 k, r.2 k) i * x i)]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib]

variable [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

/-- Move the retained slots according to π, leave all discarded slots alone. -/
def slot (π : Fin 5 → Fin 5) :
    Matrix ((Fin 5 → B) × (Fin 5 → E)) ((Fin 5 → B) × (Fin 5 → E)) ℂ :=
  Matrix.of fun i j => if (j.1 ∘ π, j.2) = i then 1 else 0

theorem slot_trace (π : Fin 5 → Fin 5) (z : ((Fin 5 → B) × (Fin 5 → E)) → ℂ) :
    (slot π * projector z).trace =
    ∑ u : Fin 5 → B, ∑ d : Fin 5 → E, z (u,d) * star (z (u ∘ π,d)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slot, of_apply, projector,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Fintype.sum_prod_type]

/-- Compression of the split into any coordinates on the last four copies. -/
def splitCompressed (W : Matrix (Fin 5 → I) H ℂ) (D : Matrix (Fin 4 → I) B ℂ) :
    Matrix (I × B) H ℂ :=
  Matrix.of fun r j => ∑ u, star (D u r.2) * W (Fin.cons r.1 u) j

omit [Fintype B] [DecidableEq B] in
theorem split_compressed_power {W : Matrix (Fin 5 → I) H ℂ}
    (D : Matrix (Fin 4 → I) B ℂ) {v : H → ℂ} {x : I → ℂ}
    (h : W *ᵥ v = power 5 x) :
    splitCompressed W D *ᵥ v = tensor x (Dᴴ *ᵥ power 4 x) := by
  funext r
  simp only [splitCompressed, Matrix.mulVec, dotProduct, of_apply, tensor, sum_mul,
    Matrix.conjTranspose_apply]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [mul_assoc, ← Finset.mul_sum]
  change star (D u r.2) * (W *ᵥ v) (Fin.cons r.1 u) = _
  rw [h, power_cons]
  ring

/-- The retained permutation pulled back through the five applications
of U. Compression to the symmetric subspace can be done afterwards. -/
def branch (U : Matrix (B × E) I ℂ) (π : Fin 5 → Fin 5) :
    Matrix (Fin 5 → I) (Fin 5 → I) ℂ := (act U)ᴴ * slot π * act U

/-- Reduced output of a gate on an unnormalized input vector. -/
def reduced (U : Matrix (B × E) I ℂ) (x : I → ℂ) : Matrix B B ℂ :=
  Matrix.of fun i j => ∑ d, (U *ᵥ x) (i,d) * star ((U *ᵥ x) (j,d))

theorem branch_trace (U : Matrix (B × E) I ℂ) (π : Fin 5 → Fin 5) (x : I → ℂ) :
    (branch U π * projector (power 5 x)).trace =
      ∑ u : Fin 5 → B, ∏ k, reduced U x (u k) (u (π k)) := by
  rw [branch, pull_trace, slot_trace]
  apply sum_congr rfl
  intro u _
  simp only [reduced, Matrix.of_apply]
  rw [Fintype.prod_sum (fun k : Fin 5 => fun d : E =>
    (U *ᵥ x) (u k,d) * star ((U *ᵥ x) (u (π k),d)))]
  apply sum_congr rfl
  intro d _
  rw [act_power, act_power, star_prod, prod_mul_distrib]
  rfl

end FiveQubit.Tensor
#print axioms FiveQubit.Tensor.branch_trace
#print axioms FiveQubit.Tensor.split_compressed_power
#print axioms FiveQubit.Tensor.compressed_trace

