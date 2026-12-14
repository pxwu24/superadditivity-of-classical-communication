import FiveQubit.Defect
import FiveQubit.FinalGateDefs
import FiveQubit.Covariance
import FiveQubit.Reduction
import FiveQubit.Moments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The mean-purity bound and its limitation

The supremum is over all normalized code inputs. A single explicit input,
the basis ket at the origin, suffices for the obstruction. The entropy bound
itself follows from a tangent inequality, valid even at zero eigenvalues.
-/
noncomputable section
namespace FiveQubit.FinalPurity
open Gates Matrix Real Finset
open scoped ComplexOrder

abbrev Input := {x : Site → ℂ // (Dual.projector x).trace = 1}

def state (x : Input) := vectorState x.val x.property

def ket00 (i : Site) : ℂ := if i = (0,0) then 1 else 0

theorem projector00 : Dual.projector ket00 = ground := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = (0,0) <;> by_cases hj : j = (0,0) <;>
    simp [Dual.projector, Matrix.vecMulVec_apply, ket00, ground, hi, hj]

def origin : Input := ⟨ket00, by rw [projector00]; exact ground_trace⟩

local instance : Nonempty Input := ⟨origin⟩

theorem state_origin : state origin = groundState := State.ext projector00

/-- The exceptional flags are 0 and 3 in the paper's powers-of-J numbering. -/
theorem purity_by_flag (i : Fin 6) :
    purity (single (state origin) (ofFin (FinalGate.idx i))) =
    if i = 0 ∨ i = 3 then 1 else 1 / 5 := by
  have h : ∀ i : Fin 6, (coordinates (ofFin (FinalGate.idx i))).2 = 0 ↔
      i = 0 ∨ i = 3 := by decide +kernel
  simp only [state_origin, single_ground_purity, h]

theorem idempotent (x : Input) : (state x).mat * (state x).mat = (state x).mat := by
  change Dual.projector x.val * Dual.projector x.val = Dual.projector x.val
  have h := x.property
  simp only [Dual.projector, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply] at h
  apply Matrix.ext
  intro i j
  simp only [Dual.projector, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc
    _ = x.val i * (∑ k, x.val k * star (x.val k)) * star (x.val j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [h, mul_one]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem purity_spectral (ρ : State I) : purity ρ = ∑ i, ρ.eig i ^ 2 := by
  rw [purity, ← sq, Moments.trace_power, Complex.ofReal_re]

theorem purity_le_one (ρ : State I) : purity ρ ≤ 1 := by
  rw [purity_spectral]
  apply le_trans _ ρ.eig_sum.le
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_of_le_one_right (ρ.eig_nonneg i)
    ((single_le_sum (f := ρ.eig) (fun j _ => ρ.eig_nonneg j) hi).trans_eq ρ.eig_sum)

def p (x : Input) := mean (fun t => purity (single (state x) t))

def pMax : ℝ := ⨆ x : Input, p x

def defectSq : ℝ := ⨆ x : Input, offDiagonal (state x)

theorem p_bounded : BddAbove (Set.range p) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (mean_mono fun t => purity_le_one (single (state x) t)).trans_eq (mean_const 1)

theorem p_le_max (x : Input) : p x ≤ pMax := le_ciSup p_bounded x

theorem p_origin : p origin = 7/15 := by rw [p, state_origin, ground_average_purity]

theorem pMax_lower : 7/15 ≤ pMax := p_origin.symm.le.trans (p_le_max _)

theorem pMax_pos : 0 < pMax := lt_of_lt_of_le (by norm_num) pMax_lower

theorem defect_formula : defectSq = 750 * pMax - 150 := by
  have h (x : Input) : offDiagonal (state x) = 750 * p x - 150 :=
    overlap_identity _ (idempotent x)
  have hle (x : Input) : offDiagonal (state x) ≤ 750 * pMax - 150 := by
    rw [h]
    linarith only [p_le_max x]
  have hb : BddAbove (Set.range fun x : Input => offDiagonal (state x)) := by
    refine ⟨750 * pMax - 150, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hle x
  refine le_antisymm (ciSup_le hle) ?_
  have hp : pMax ≤ (defectSq + 150)/750 := by
    apply ciSup_le
    intro x
    have ho : offDiagonal (state x) ≤ defectSq := le_ciSup hb x
    linarith only [ho, h x]
  linarith only [hp]

theorem defect_lower : 200 ≤ defectSq := by rw [defect_formula]; linarith only [pMax_lower]

theorem defect_gt_fourteen : 14 < √defectSq := by
  have h := defect_lower
  nlinarith only [h, Real.sq_sqrt (show 0 ≤ defectSq by linarith), Real.sqrt_nonneg defectSq]

theorem defect_normalization : 1 + defectSq / 150 = 5 * pMax := by
  rw [defect_formula]
  ring

theorem code_bound_equivalence (s : ℝ) :
    log 150 - log (1 + defectSq / 150) ≤ log 150 - log 5 + s ↔ -log pMax ≤ s := by
  rw [defect_normalization, log_mul (by norm_num) pMax_pos.ne']
  constructor <;> intro h <;> linarith only [h]

theorem scalar_tangent (x τ : ℝ) (hx : 0 ≤ x) (ht : 0 < τ) :
    x * (1 - log τ) - x ^ 2 / τ ≤ negMulLog x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  have hi := log_le_sub_one_of_pos (div_pos h ht)
  rw [log_div h.ne' ht.ne'] at hi
  have hm := mul_le_mul_of_nonneg_left hi h.le
  rw [negMulLog_def]
  rw [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

theorem entropy_tangent (ρ : State I) (τ : ℝ) (ht : 0 < τ) :
    1 - log τ - purity ρ / τ ≤ ρ.entropy := by
  have h := sum_le_sum (s := univ) (fun i _ => scalar_tangent _ τ (ρ.eig_nonneg i) ht)
  rw [sum_sub_distrib, ← sum_mul, ← sum_div, ρ.eig_sum, one_mul, ← purity_spectral] at h
  exact h

theorem mean_tangent (x : Input) (τ : ℝ) (ht : 0 < τ) :
    1 - log τ - p x / τ ≤ avgS (single (state x)) := by
  have h := mean_mono (fun t => entropy_tangent (single (state x) t) τ ht)
  have e : mean (fun t => 1 - log τ - purity (single (state x) t) / τ) =
      1 - log τ - p x / τ := by
    conv_rhs => lhs; rw [← mean_const (T := Flag) (1 - log τ)]
    simp only [p, mean, sum_sub_distrib, ← sum_div, mul_sub]
    ring
  rw [e] at h
  exact h

theorem purity_bound : - log pMax ≤ s₁ := by
  apply (le_s₁_iff _).mpr
  intro x hx
  let y : Input := ⟨x,hx⟩
  apply le_trans _ (mean_tangent y pMax pMax_pos)
  linarith only [(div_le_one pMax_pos).mpr (p_le_max y)]

theorem purity_barrier : -log pMax ≤ log (15/7) ∧ log (15/7) < log 5 / 2 := by
  rw [show (15/7:ℝ) = (7/15)⁻¹ by norm_num, log_inv]
  have h := purity_obstruction
  rw [ground_average_purity] at h
  exact ⟨neg_le_neg (log_le_log (by norm_num) pMax_lower), h⟩

theorem purity_shortfall : -log pMax < log 5 / 2 :=
  purity_barrier.1.trans_lt purity_barrier.2

def binaryD (r q : ℝ) := r * log (r/q) + (1-r) * log ((1-r)/(1-q))

theorem binary_bound : binaryD (1/6) (1/150) / 150 < 0.0027 := by
  unfold binaryD
  rw [show (1/6:ℝ)/(1/150) = 5^2 by norm_num, log_pow,
      show (1 - 1/6:ℝ)/(1 - 1/150) = 125/149 by norm_num]
  norm_num
  linarith only [log_five_lt_d9, log_le_sub_one_of_pos (show (0:ℝ) < 125/149 by norm_num)]

theorem binary_comparison : binaryD (1/6) (1/150) / 150 < log 5 := by
  linarith only [binary_bound, log_five_gt_d9]

#print axioms purity_bound
#print axioms purity_shortfall
#print axioms defect_formula
#print axioms defect_gt_fourteen
#print axioms binary_comparison
end FiveQubit.FinalPurity
