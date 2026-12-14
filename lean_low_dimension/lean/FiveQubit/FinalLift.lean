import FiveQubit.FinalScalarDefs
import FiveQubit.Explicit

/-!
# Four single-cycle terms of the final Letter

The Hermitian lift is expressed with a representative of each cycle
class. It is independent of the earlier mixed-power scalar polynomial.
The dual bound below is an implication with an explicit witness premise.
-/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Final

open FiveQubit.Gates
open FiveQubit.Dual (projector)
open FiveQubit.Tensor (Full branch reduced_single branch_trace power pull_trace
  symmetrized_trace splitCompressed compressed_trace split_compressed_power
  W5 W4 W5_isometry W5_range H5 H4)

def lift {I : Type} [Fintype I] (M : Matrix I I ℂ) : ℂ :=
  (103384 * Moments.permTrace M ![1,0,2,3,4] - 182890 * Moments.permTrace M ![1,2,0,3,4]
    + 175592 * Moments.permTrace M ![1,2,3,0,4] - 65336 * Moments.permTrace M ![1,2,3,4,0]) / 10000

theorem lift_eq {I : Type} [Fintype I] [DecidableEq I] (ρ : State I) :
    lift ρ.mat = (moment ρ.eig : ℂ) := by
  unfold lift moment
  rw [Moments.pair, Moments.triple, Moments.quadruple, Moments.quintuple, ρ.tr_one]
  simp only [mul_one, Moments.trace_power]
  push_cast
  ring

def polynomial (t : Flag) : Matrix Full Full ℂ :=
  (10000 : ℂ)⁻¹ •
    ((103384 : ℂ) • branch (U t) ![1,0,2,3,4] - (182890 : ℂ) • branch (U t) ![1,2,0,3,4]
    + (175592 : ℂ) • branch (U t) ![1,2,3,0,4] - (65336 : ℂ) • branch (U t) ![1,2,3,4,0])

theorem polynomial_trace (t : Flag) (x : Site → ℂ) (hx : (projector x).trace = 1) :
    (polynomial t * projector (power 5 x)).trace =
      (moment (single (vectorState x hx) t).eig : ℂ) := by
  rw [← lift_eq, ← reduced_single]
  simp only [polynomial, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, trace_add,
    trace_sub, trace_smul, smul_eq_mul, branch_trace, lift, Moments.permTrace]
  rw [div_eq_mul_inv, mul_comm]

def flagAverage : Matrix Full Full ℂ :=
  ((Fintype.card Flag : ℝ)⁻¹) • ∑ t : Flag, polynomial t

def momentOperator {H : Type} (W : Matrix Full H ℂ) : Matrix H H ℂ :=
  Wᴴ * ((1 / 2 : ℝ) • (flagAverage + flagAverageᴴ)) * W

theorem hermitian {H : Type} (W : Matrix Full H ℂ) :
    (momentOperator W).IsHermitian := by
  change (momentOperator W)ᴴ = momentOperator W
  simp only [momentOperator, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, star_trivial,
    add_comm flagAverageᴴ, Matrix.mul_assoc]

theorem average_trace (x : Site → ℂ) (hx : (projector x).trace = 1) :
    (flagAverage * projector (power 5 x)).trace =
      (mean (fun t => moment (single (vectorState x hx) t).eig) : ℂ) := by
  simp only [flagAverage, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
    polynomial_trace _ _ hx, mean, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum]

variable {H : Type} [Fintype H]

theorem moment_trace {W : Matrix Full H ℂ} {v : H → ℂ} {x : Site → ℂ}
    (hx : (projector x).trace = 1) (h : W *ᵥ v = power 5 x) :
    (momentOperator W * projector v).trace.re =
      mean (fun t => moment (single (vectorState x hx) t).eig) := by
  rw [momentOperator, pull_trace, h, symmetrized_trace, average_trace _ hx, Complex.ofReal_re]

variable {B : Type} [Fintype B] [DecidableEq H]

def Fits (S : Matrix (Site × B) H ℂ) (M : Matrix H H ℂ) : Prop :=
  ∀ (x : Site → ℂ) (hx : (Dual.projector x).trace = 1),
    ∃ (v : H → ℂ) (b : B → ℂ),
      (Dual.projector v).trace = 1 ∧ S *ᵥ v = Dual.tensor x b ∧
      mean (fun t => moment (single (vectorState x hx) t).eig) =
         (M * Dual.projector v).trace.re

theorem fits (W : Matrix Full H ℂ) (D : Matrix (Fin 4 → Site) B ℂ)
    (hW : Wᴴ * W = 1)
    (hspan : ∀ (x : Site → ℂ), (projector x).trace = 1 → ∃ v, W *ᵥ v = power 5 x) :
    Fits (splitCompressed W D) (momentOperator W) := by
  intro x hx
  obtain ⟨v,hv⟩ := hspan x hx
  exact ⟨v, Dᴴ *ᵥ power 4 x, compressed_trace hW hv hx, split_compressed_power D hv,
    (moment_trace hx hv).symm⟩

theorem explicit_fits : Fits (splitCompressed W5 W4) (momentOperator W5) :=
  fits W5 W4 W5_isometry (fun x _ => W5_range x)

/-- The concrete target of the final integer verification. -/
def DualInequality : Prop :=
  ∃ Q : Matrix (Site × H4) (Site × H4) ℂ, Q.PosSemidef ∧
    ((2.269711 : ℝ) • (1 : Matrix H5 H5 ℂ) -
      (momentOperator W5 + Dual.adj (splitCompressed W5 W4) Q)).PosSemidef

/-- The final dual inequality bounds every feasible point of the maximization. -/
theorem sdp_bound (d : DualInequality) (X : Matrix H5 H5 ℂ)
    (hX : X.PosSemidef) (hn : X.trace = 1)
    (hJ : (Dual.J (splitCompressed W5 W4) X).PosSemidef) :
    (momentOperator W5 * X).trace.re ≤ 2.269711 := by
  obtain ⟨Q,hQ,hdual⟩ := d
  exact Dual.sdp_bound hQ hdual hX hn hJ

/-- The relaxation includes the fifth tensor power of every normalized input. -/
theorem product_bound (d : DualInequality) (x : Site → ℂ)
    (hx : (projector x).trace = 1) :
    mean (fun t => moment (single (vectorState x hx) t).eig) ≤ 2.269711 := by
  obtain ⟨v,b,hv,ht,hval⟩ := explicit_fits x hx
  rw [hval]
  exact sdp_bound d _ (Dual.projector_psd _) hv (Dual.product_feasible ht)

end FiveQubit.Final

#print axioms FiveQubit.Final.hermitian
#print axioms FiveQubit.Final.explicit_fits
#print axioms FiveQubit.Final.sdp_bound
#print axioms FiveQubit.Final.product_bound
