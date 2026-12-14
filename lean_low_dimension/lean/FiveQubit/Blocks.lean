import FiveQubit.Explicit
import FiveQubit.Operator

/-!
# From block tests to the explicit dual inequality

The witness is positive for all choices of factors. The unresolved
checks are written as fields of `Tests`, without any file or optimizer
inside the trusted proof. In particular, this implication alone does
not supply a passing set of blocks.
-/

noncomputable section
namespace FiveQubit.Blocks
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open FiveQubit.Tensor FiveQubit.Gates

abbrev Relative := Matrix H4 H4 ℂ
abbrev Signed := Matrix (Site × H4) (Site × H4) ℂ

/-- Columns of F are the individual Gram factors concatenated after
placing each in its character block. B is the proposed coordinate
change, and turn contains the exact 36 relative rotations.
T maps the mean/difference coordinates back to the signed space. -/
structure Factors where
  F : Relative
  B : Relative
  turn : Fin 36 → Relative
  T : Signed

/-- Exact average, even if the proposed basis is not orthogonal. -/
def averaged (d : Factors) : Relative :=
  ((Fintype.card (Fin 36) : ℝ)⁻¹) •
    ∑ g, d.turn g * (d.B * (d.F * d.Fᴴ) * d.Bᴴ) * (d.turn g)ᴴ

def witness (d : Factors) : Signed :=
  d.T * ((1/5 : ℝ) • Matrix.kroneckerMap (· * ·) (1 : Matrix Site Site ℂ) (averaged d)) * d.Tᴴ

theorem witness_psd (d : Factors) : (witness d).PosSemidef := by
  have hg : (averaged d).PosSemidef := Dual.averaged_gram_psd d.F d.B d.turn
  exact (Dual.mean_tensor_psd (ι := Site) hg).mul_mul_conjTranspose_same d.T

/-- The concrete left side of Eq. (26). -/
def target (d : Factors) : Matrix H5 H5 ℂ :=
  momentOperator W5 + Dual.adj (splitCompressed W5 W4) (witness d)

abbrev Small (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Data for one representative, including a decomposition of the
negative of the exact residual into the errors in Table I. -/
structure Block (n : ℕ) where
  A : Small n
  R : Small n
  rotation : Small n
  compression : Small n
  moment : Small n
  residual : Small n
  rounding : Small n

/-- `assignment` selects a representative for each of the 625 sectors.
Each column map already incorporates the unitary that transports the
representative to this sector. -/
structure Data where
  factors : Factors
  size : Fin 25 → ℕ
  assignment : Fin 625 → Fin 25
  U : (i : Fin 625) → Matrix H5 (Fin (size (assignment i))) ℂ
  block : (k : Fin 25) → Block (size k)

/-- The matrix equalities and error bounds still required on concrete data.
All matrix norms below are Euclidean operator norms. -/
structure Tests (d : Data) : Prop where
  resolution : ∑ i, d.U i * (d.U i)ᴴ = (1 : Matrix H5 H5 ℂ)
  intertwines : ∀ i, target d.factors * d.U i = d.U i * (d.block (d.assignment i)).A
  dimension : ∀ k, d.size k ≤ 195
  hermitian : ∀ k, (d.block k).A.IsHermitian
  residual_identity : ∀ k, let b := d.block k
    b.A + b.R * b.Rᴴ - (2.04320 : ℝ) • 1 =
      b.rotation + b.compression + b.moment + (b.residual + b.rounding)
  rotation : ∀ k, ‖(d.block k).rotation‖ ≤ 0.000005
  compression : ∀ k, ‖(d.block k).compression‖ ≤ 0.000004
  moment : ∀ k, ‖(d.block k).moment‖ ≤ 0.000001
  real_part : ∀ k i j, |((d.block k).residual i j).re| ≤ 1 / 2^31
  imag_part : ∀ k i j, |((d.block k).residual i j).im| ≤ 1 / 2^31
  rounding : ∀ k, ‖(d.block k).rounding‖ ≤ (9*195+2*195*4)/2^45

theorem dual_of_tests {d : Data} (h : Tests d) : DualInequality := by
  refine ⟨witness d.factors, witness_psd _, ?_⟩
  refine Dual.certificate_from_blocks (n := fun k => Fin (d.size k))
    (A := target d.factors) d.assignment d.U
    (fun k => (d.block k).A) (fun k => (d.block k).R)
    (fun k => (d.block k).rotation) (fun k => (d.block k).compression)
    (fun k => (d.block k).moment) (fun k => (d.block k).residual + (d.block k).rounding)
    h.resolution h.intertwines h.hermitian h.residual_identity h.rotation h.compression h.moment ?_
  intro k
  exact Dual.residual_with_rounding (by rw [Fintype.card_fin]; exact h.dimension k)
    (h.real_part k) (h.imag_part k) (h.rounding k)

theorem entropy_of_tests {d : Data} (h : Tests d) (ρ : State (Fin 32)) :
    0.80527 ≤ avgS (one ρ) := uniform_entropy (dual_of_tests h) ρ

end FiveQubit.Blocks

#print axioms FiveQubit.Blocks.witness_psd
#print axioms FiveQubit.Blocks.entropy_of_tests

