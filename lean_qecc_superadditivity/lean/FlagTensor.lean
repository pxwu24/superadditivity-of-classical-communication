import PauliHolevo
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The physical tensor product of two flagged Kraus channels reads the
pair of classical labels. The identity holds on arbitrary joint matrices.
The second result gives the product twirl on arbitrary, including
entangled, inputs from two one-system twirls. -/
namespace QECShor.FlagTensor
open Matrix Finset
open scoped Matrix Kronecker BigOperators
noncomputable section
variable {Z W D E N M S T : Type*}
  [Fintype Z] [Fintype W] [Fintype D] [Fintype E] [Fintype N] [Fintype M]
  [DecidableEq Z] [DecidableEq W] [DecidableEq D] [DecidableEq E]
  [Fintype S] [Fintype T]
abbrev Sq (α : Type*) := Matrix α α ℂ

def readFlag (z : Z) : Matrix D (Z × D) ℂ :=
  fun i p => if (z,i) = p then 1 else 0

def dressed (U : Z → Sq N) (K : S → Matrix N D ℂ) (z : Z) (s : S) :=
  U z * K s * readFlag z

/-- Kraus products for independent uses can first read the two flag
registers, then apply the two data channels and the two rotations. -/
theorem product_flag_formula (U : Z → Sq N) (V : W → Sq M)
    (A : S → Matrix N D ℂ) (B : T → Matrix M E ℂ)
    (X : Sq ((Z × D) × (W × E))) :
    (∑ z, ∑ w, ∑ s, ∑ t,
      (dressed U A z s ⊗ₖ dressed V B w t) * X * (dressed U A z s ⊗ₖ dressed V B w t)ᴴ) =
    ∑ z, ∑ w,
      (U z ⊗ₖ V w) *
        (∑ s, ∑ t, (A s ⊗ₖ B t) * ((readFlag z ⊗ₖ readFlag w) * X * (readFlag z ⊗ₖ readFlag w)ᴴ) *
          (A s ⊗ₖ B t)ᴴ) * (U z ⊗ₖ V w)ᴴ := by
  simp only [dressed, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem readFlag_pair (z : Z) (w : W) (X : Sq ((Z × D) × (W × E))) :
    (readFlag z ⊗ₖ readFlag w) * X * (readFlag z ⊗ₖ readFlag w)ᴴ =
      X.submatrix (fun p : D × E => ((z,p.1),(w,p.2)))
        (fun p : D × E => ((z,p.1),(w,p.2))) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, readFlag, Matrix.submatrix_apply, ite_mul, mul_ite, apply_ite, ite_and]

variable [DecidableEq N] [DecidableEq M]

theorem product_twirl (U : Z → Sq N) (V : W → Sq M) (p q : ℂ)
    (hu : ∀ A : Sq N, ∑ z, U z * A * (U z)ᴴ = (p * A.trace) • 1)
    (hv : ∀ B : Sq M, ∑ w, V w * B * (V w)ᴴ = (q * B.trace) • 1)
    (X : Sq (N × M)) :
    (∑ z, ∑ w, (U z ⊗ₖ V w) * X * (U z ⊗ₖ V w)ᴴ) = (p * q * X.trace) • 1 := by
  let tw := fun A : Sq (N × M) => ∑ z, ∑ w, (U z ⊗ₖ V w) * A * (U z ⊗ₖ V w)ᴴ
  change tw X = _
  have pure (A : Sq N) (B : Sq M) : tw (A ⊗ₖ B) = (p * q * (A ⊗ₖ B).trace) • 1 := by
    have h : tw (A ⊗ₖ B) = (∑ z, U z * A * (U z)ᴴ) ⊗ₖ (∑ w, V w * B * (V w)ᴴ) := by
      ext ⟨i,j⟩ ⟨a,b⟩
      simp only [tw, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h, hu, hv, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      smul_smul, Matrix.trace_kronecker]
    congr 1
    ring
  induction X using Matrix.induction_on' with
  | h_zero => simp [tw]
  | h_add A B hA hB =>
    have hadd : tw (A+B) = tw A + tw B := by simp [tw, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
    rw [hadd, hA, hB, Matrix.trace_add, mul_add, add_smul]
  | h_std_basis i j a =>
    obtain ⟨i₁,i₂⟩ := i
    obtain ⟨j₁,j₂⟩ := j
    simpa only [Matrix.single_kronecker_single, mul_one] using
      pure (Matrix.single i₁ j₁ a) (Matrix.single i₂ j₂ 1)

/-- Twirling each Pauli register depolarizes their entire joint matrix. -/
theorem pauli_pair_twirl {b c : ℕ} (X : Sq (QECPauli.Bits b × QECPauli.Bits c)) :
    let U := fun z : QECPauli.Bits b × QECPauli.Bits b => QECPauli.pauli z.1 z.2
    let V := fun w : QECPauli.Bits c × QECPauli.Bits c => QECPauli.pauli w.1 w.2
    (∑ z, ∑ w, (U z ⊗ₖ V w) * X * (U z ⊗ₖ V w)ᴴ) =
      ((2:ℂ)^b * 2^c * X.trace) • 1 := by
  apply product_twirl <;> intro A <;> simpa [Fintype.sum_prod_type] using QECPauli.twirl A

#print axioms product_flag_formula
#print axioms pauli_pair_twirl
end
end QECShor.FlagTensor
