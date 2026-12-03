module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

/-! Supporting claims for the 50-qubit construction. The finite computations here
use exact real arithmetic. Analytic inputs not proved here are explicit hypotheses. -/

namespace QECC.Construction

open Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

/-- Cancellation in the compression of the accepted branch (Supplement, Lemma 1).
The common left factor in each controlled block disappears. -/
theorem relative_compression {a d : Type*} [Fintype a] [Fintype d] [DecidableEq d]
    (Q B D : a → Matrix d d ℂ) (hQ : ∀ j, Q j * (Q j)ᴴ = 1) (weight : ℂ) :
    weight • (∑ j, ((Q j)ᴴ * B j)ᴴ * ((Q j)ᴴ * D j)) =
    weight • (∑ j, (B j)ᴴ * D j) := by
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Q j), hQ j, Matrix.one_mul]

/-- A unitary compared to itself produces an identity block. In particular, all
the rotation blocks in the first error simplify to the identity. -/
theorem first_error_blocks {a d : Type*} [Fintype d] [DecidableEq d]
    (Q : a → Matrix d d ℂ) (hQ : ∀ j, (Q j)ᴴ * Q j = 1) :
    (fun j ↦ (Q j)ᴴ * Q j) = fun _ ↦ 1 := funext hQ

/-- The telescoping bound used for positivity of the Fejér weights. Index zero
represents the manuscript's first summand. -/
theorem fejer_telescoping (N : ℕ) :
    2 * ∑ j ∈ range N, 1 / (4 * ((j : ℝ) + 1)^2 - 1) =
      1 - 1 / (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have hd : (4 * ((N : ℝ) + 1)^2 - 1) ≠ 0 := by
      have hn : 0 ≤ (N : ℝ) := by positivity
      nlinarith [sq_nonneg (N : ℝ)]
    field_simp
    ring

/-- Positivity at every angle, hence in particular at each quadrature node. -/
theorem fejer_weight_pos (N M : ℕ) (hM : 0 < M) (α : ℝ) :
    0 < (1 - 2 * ∑ j ∈ range N,
      Real.cos (2 * ((j : ℝ) + 1) * α) / (4 * ((j : ℝ) + 1)^2 - 1)) / (M : ℝ) := by
  have hmajor : (∑ j ∈ range N,
        Real.cos (2 * ((j : ℝ) + 1) * α) / (4 * ((j : ℝ) + 1)^2 - 1)) ≤
      ∑ j ∈ range N, 1 / (4 * ((j : ℝ) + 1)^2 - 1) := by
    apply sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_right (Real.cos_le_one _)
    have hj : 0 ≤ (j : ℝ) := by positivity
    nlinarith [sq_nonneg (j : ℝ)]
  have hrecip : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) := by positivity
  apply div_pos _ (by exact_mod_cast hM)
  linarith [fejer_telescoping N]

/-- A finite weighted parameter list has a value whose continuation mean does
not exceed its average. This supplies the existence needed for the first-value rule. -/
theorem exists_choice_le_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (w value : ι → ℝ) (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) :
    ∃ i, value i ≤ ∑ j, w j * value j := by
  let mean := ∑ j, w j * value j
  by_contra! h
  have hlt : (∑ i, w i * mean) < ∑ i, w i * value i :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦
      mul_lt_mul_of_pos_left (h i) (hw i)
  rw [← Finset.sum_mul, hn, one_mul] at hlt
  exact (lt_irrefl mean) hlt

/-- A finite sequence of parameter choices, including branches with different
numbers of possible values. A leaf records the value of the objective. -/
inductive ParameterTree where
  | leaf (objective : ℝ)
  | node (n : ℕ) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1)
      (child : Fin (n+1) → ParameterTree)

structure Selection where
  mean : ℝ
  value : ℝ
  value_le_mean : value ≤ mean

/-- Evaluate the manuscript's ordered choice rule at every level. Choosing the
minimum eligible index implements the stated tie break. -/
noncomputable def select : ParameterTree → Selection := by
  classical
  refine fun t ↦ ParameterTree.rec (motive := fun _ ↦ Selection) ?_ ?_ t
  · exact fun v ↦ ⟨v, v, le_rfl⟩
  · intro n w hw hn _child result
    let mean := ∑ i, w i * (result i).mean
    let good := univ.filter (fun i ↦ (result i).mean ≤ mean)
    have hx : good.Nonempty := by
      obtain ⟨j, hj⟩ := exists_choice_le_mean w (fun i ↦ (result i).mean) hw hn
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let first := good.min' hx
    have hfirst : (result first).mean ≤ mean := (mem_filter.mp (good.min'_mem hx)).2
    exact ⟨mean, (result first).value, (result first).value_le_mean.trans hfirst⟩

/-- For an objective with mean less than one the entire ordered rule produces
a terminal value less than one, regardless of the number of parameters. -/
theorem selected_objective_lt_one (t : ParameterTree) (h : (select t).mean < 1) :
    (select t).value < 1 := (select t).value_le_mean.trans_lt h

/-- The coefficient in the exponential bound of the Haar-mean lemma is strictly
larger than the printed decimal. -/
theorem haar_exponent_margin :
    (0.011 : ℝ) < 32 * (0.287 * (2 / 9) + Real.log (1 - 2 / 9) + 2 / 9) - Real.log 3 := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (2 : ℝ) / 9) (by norm_num) 9
  have hlo := (abs_le.mp hz).1
  norm_num [Finset.sum_range_succ] at hlo ⊢
  linarith [Real.log_three_lt_d9]

/-- The prefactor `1001` in the sphere covering fits the available exponent. -/
theorem log_covering_lt : Real.log 1001 < 7 := by
  have h := Real.log_lt_log (show (0 : ℝ) < 1001 by norm_num)
    (show (1001 : ℝ) < 2 ^ 10 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

/-- Numerical part of the trace contribution, with the specified `k` and `m`. -/
theorem trace_contribution :
    (10 : ℝ)^6 / (2^44)^2 * (2^17 * (2^17-1) / 32) < 1.8 / 10^12 := by norm_num

/-- In a cap of the stated radius the convex combination of Rayleigh quotients
crosses the prescribed detection level. -/
theorem cap_rayleigh_threshold {C κ eigen y : ℝ} (hc : 0.433 < C)
    (hk : 2/3 ≤ κ) (hk' : κ ≤ 1) (hl : 0.998 * C ≤ eigen) (hy : -0.005 * C ≤ y) :
    0.287 < κ * eigen + (1-κ) * y := by
  have h1 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ κ)
  have h2 := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1 - κ)
  have h3 := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ C)
  nlinarith

end QECC.Construction
