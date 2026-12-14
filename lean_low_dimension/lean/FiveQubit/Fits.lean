import FiveQubit.One
import FiveQubit.Tensor
import FiveQubit.Moments

/-!
# The concrete moment operator in the five-copy SDP

This file constructs the flag-averaged Hermitian operator and the
partial-transpose embedding in any proposed symmetric coordinates.
The input required of the five-copy coordinates is an isometry W
whose range contains the fifth tensor powers of normalized vectors.
-/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Tensor

open FiveQubit.Dual FiveQubit.Gates

abbrev Full := Fin 5 → Site

/-- The linear combination in Eq. (22), pulled back through the chosen gate. -/
def polynomial (t : Flag) : Matrix Full Full ℂ :=
  (10000 : ℂ)⁻¹ •
    ((75787 : ℂ) • branch (U t) ![1,0,2,3,4] - (127580 : ℂ) • branch (U t) ![1,2,0,3,4]
    + (76641 : ℂ) • branch (U t) ![1,2,3,0,4] + (58795 : ℂ) • branch (U t) ![1,0,3,2,4]
    + (29267 : ℂ) • branch (U t) ![1,2,3,4,0] - (84425 : ℂ) • branch (U t) ![1,2,0,4,3])

/-- The coordinates of the reduced physical output agree with the contraction. -/
theorem reduced_single (t : Flag) (x : Site → ℂ) (hx : (projector x).trace = 1) :
    reduced (U t) x = (single (vectorState x hx) t).mat := by
  apply Matrix.ext
  intro i j
  simp only [single, vectorState, State.keep, State.encode, project_push,
    Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

theorem polynomial_trace (t : Flag) (x : Site → ℂ) (hx : (projector x).trace = 1) :
    (polynomial t * projector (power 5 x)).trace =
      (Simplex.moment (single (vectorState x hx) t).eig : ℂ) := by
  rw [← Moments.lift_eq, ← reduced_single]
  simp only [polynomial, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, trace_add,
    trace_sub, trace_smul, smul_eq_mul, branch_trace, Moments.lift, Moments.permTrace]
  rw [div_eq_mul_inv, mul_comm]

/-- Hermitian part of the average over all six choices of gate. -/
def average : Matrix Full Full ℂ :=
  ((Fintype.card Flag : ℝ)⁻¹) • ∑ t : Flag, polynomial t

def momentOperator {H : Type} (W : Matrix Full H ℂ) : Matrix H H ℂ :=
  Wᴴ * ((1 / 2 : ℝ) • (average + averageᴴ)) * W

theorem average_trace (x : Site → ℂ) (hx : (projector x).trace = 1) :
    (average * projector (power 5 x)).trace =
      (mean (fun t => Simplex.moment (single (vectorState x hx) t).eig) : ℂ) := by
  simp only [average, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
    polynomial_trace _ _ hx, mean, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum]

variable {H : Type} [Fintype H]

theorem symmetrized_trace (A : Matrix H H ℂ) (v : H → ℂ) :
    (((1 / 2 : ℝ) • (A + Aᴴ)) * projector v).trace.re = (A * projector v).trace.re := by
  have h : (Aᴴ * projector v).trace = star ((A * projector v).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (projector_psd v).isHermitian.eq, Matrix.trace_mul_comm]
  rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, h, Complex.smul_re,
    smul_eq_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

theorem moment_trace {W : Matrix Full H ℂ} {v : H → ℂ} {x : Site → ℂ}
    (hx : (projector x).trace = 1) (h : W *ᵥ v = power 5 x) :
    (momentOperator W * projector v).trace.re =
      mean (fun t => Simplex.moment (single (vectorState x hx) t).eig) := by
  rw [momentOperator, pull_trace, h, symmetrized_trace, average_trace _ hx, Complex.ofReal_re]

variable {B : Type} [Fintype B] [DecidableEq H]

theorem fits (W : Matrix Full H ℂ) (D : Matrix (Fin 4 → Site) B ℂ)
    (hW : Wᴴ * W = 1)
    (hspan : ∀ (x : Site → ℂ), (projector x).trace = 1 → ∃ v, W *ᵥ v = power 5 x) :
    Fits (splitCompressed W D) (momentOperator W) := by
  intro x hx
  obtain ⟨v,hv⟩ := hspan x hx
  exact ⟨v, Dᴴ *ᵥ power 4 x, compressed_trace hW hv hx, split_compressed_power D hv,
    (moment_trace hx hv).symm⟩

end FiveQubit.Tensor

#print axioms FiveQubit.Tensor.fits

