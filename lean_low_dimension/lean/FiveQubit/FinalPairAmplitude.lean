import FiveQubit.FinalGate
import FiveQubit.FinalPairRank

/-!
# From the two power kernels to the spectrum
The retained labels are the rows and the discarded labels the columns.
Here the message phase is included directly in the two Fourier sums.
-/

noncomputable section
namespace FiveQubit.FinalPair
open FiveQubit.Geometry FiveQubit.FinalGate
open Matrix ZMod AddChar
open scoped Matrix Classical
set_option maxHeartbeats 1800000
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def raw (i j : Flag) (c : F) (m : K) : Matrix K K ℂ := Matrix.of fun z u =>
  (25:ℂ)⁻¹ * ((∑ h, (J^i.val) (z.1+2*u.1) h * stdAddChar (c*h*(z.2+u.2))) *
    (∑ k, (J^j.val) (z.2+2*u.2) k * stdAddChar ((1:F)*k*(z.1+u.1-m.1))) *
    stdAddChar (m.2*(z.1+u.1)))

def input (c : F) (m : K) : Matrix K K ℂ := Matrix.of fun x y =>
  (25:ℂ)⁻¹ * stdAddChar (x.1 * y.2 + c * x.2 * y.1 + m.2 * x.1 - m.1 * y.2)

theorem input_two (m : K) : input 2 m = Gates.message m.1 m.2 := rfl

def process (i j : Flag) (A : Matrix K K ℂ) : Matrix K K ℂ := Matrix.of fun z u =>
  ∑ r : F, ∑ h : F, ∑ t : F, ∑ k : F,
    Gates.U (Gates.ofFin (idx i)) (z.1,u.1) (r,h) *
    Gates.U (Gates.ofFin (idx j)) (z.2,u.2) (t,k) * A (r,h) (t,k)

theorem process_entry (i j : Flag) (A : Matrix K K ℂ) (z u : K) :
    process i j A z u = ∑ h : F, ∑ k : F,
      (J^i.val) (z.1+2*u.1) h * (J^j.val) (z.2+2*u.2) k *
        A (z.1+u.1,h) (z.2+u.2,k) := by
  have hh (x y r : F) : x = r-y ↔ x+y=r := eq_sub_iff_add_eq
  have hp (x y : F) : x+y+y = x+2*y := by ring
  simp only [process, Matrix.of_apply, U_power, hh, ite_mul, mul_ite, zero_mul, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hp]

theorem process_raw (i j : Flag) (c : F) (m : K) :
    process i j (input c m) = raw i j c m := by
  ext z u
  rw [process_entry,raw,Matrix.of_apply]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [input,Matrix.of_apply]
  have he (r t : F) : r*k + c*h*t + m.2*r - m.1*k =
      c*h*t + (1:F)*k*(r-m.1) + m.2*r := by ring
  simp only [he, map_add_eq_mul]
  ring

def retained (i j : Flag) (c : F) (m : K) (z : K) :=
  qform i j c z + inner (message j m) z

def discarded (i j : Flag) (c : F) (m : K) (u : K) :=
  gaussPhase (α i) (β i) c (2*u.1) u.2 +
  gaussPhase (α j) (β j) 1 (2*u.2) (u.1-m.1) + m.2*u.1

private theorem split_phase (i j : Flag) (c : F) (m z u : K) :
    gaussPhase (α i) (β i) c (z.1+2*u.1) (z.2+u.2) +
      gaussPhase (α j) (β j) 1 (z.2+2*u.2) (z.1+u.1-m.1) + m.2*(z.1+u.1) =
    retained i j c m z + discarded i j c m u + linear i j c z u := by
  change _ = retained i j c m z + discarded i j c m u + inner (dt i j c z) u
  have h := mixed i j c z u
  simp only [expn,retained,discarded,message,inner,gaussPhase,Prod.fst_zero,Prod.snd_zero] at *
  have h2 : 2 * ((2 : F)⁻¹) = 1 := mul_inv_cancel₀ (by decide)
  linear_combination h + (z.1 * α j * m.1) * h2

private theorem norm_factor : Gates.scale (Fintype.card K * Fintype.card K) = (25:ℂ)⁻¹ := by
  have hs : Real.sqrt 625 = 25 := by
    rw [show (625:ℝ) = 25^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Gates.scale, Fintype.card_prod, ZMod.card, hs]

theorem amplitude (i j : Flag) (c : F) (m : K) :
    raw i j c m = (sign i * sign j) •
      Flat.amp (linear i j c) (retained i j c m) (discarded i j c m) := by
  ext z u
  rw [raw,Matrix.of_apply,FinalGate.kernel,FinalGate.kernel,Matrix.smul_apply,
    smul_eq_mul,Flat.amp,Matrix.of_apply,norm_factor,← split_phase]
  unfold gaussPhase
  simp only [map_add_eq_mul]
  ring

theorem spectrum (i j : Flag) (c : F) (m : K) :
    ∃ P : Matrix K K ℂ, Pᴴ = P ∧ P * P = P ∧ P.rank = count c ∧
      raw i j c m * (raw i j c m)ᴴ = (count c : ℂ)⁻¹ • P := by
  have hs : (sign i * sign j) * star (sign i * sign j) = 1 := by
    unfold sign
    split_ifs <;> simp
  rw [amplitude, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hs, one_smul]
  exact conditional_rank i j c _ _

theorem output_spectrum (i j : Flag) (c : F) (m : K) :
    ∃ P : Matrix K K ℂ, Pᴴ = P ∧ P * P = P ∧ P.rank = count c ∧
      process i j (input c m) * (process i j (input c m))ᴴ = (count c : ℂ)⁻¹ • P := by
  rw [process_raw]
  exact spectrum i j c m

end FiveQubit.FinalPair
#print axioms FiveQubit.FinalPair.output_spectrum
