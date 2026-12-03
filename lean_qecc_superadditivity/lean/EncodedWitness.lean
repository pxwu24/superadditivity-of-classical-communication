import TensorLabelMinimum
import Numbers

/-! Restriction of the label channel to the logical input. The same
entangled test state is prepared by encoding a Bell state on the two
logical registers. The two entropy estimates therefore survive restriction. -/
namespace QECC.Logical
open Matrix Finset QECC.Tensor QECC.LabelOutput QECVerification
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section

variable {k n d : ℕ} [NeZero k] [NeZero n] [NeZero d]

def encode {α β : Type*} [Fintype α] [Fintype β]
    (J : Matrix β α ℂ) (ρ : Matrix α α ℂ) := J * ρ * Jᴴ

theorem encode_state {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (J : Matrix β α ℂ) (hJ : Jᴴ * J = 1) (ρ : Matrix α α ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (encode J ρ).PosSemidef ∧ (encode J ρ).trace = 1 :=
  ⟨hp.mul_mul_conjTranspose_same J, by rw [encode, Matrix.trace_mul_cycle, hJ, Matrix.one_mul, ht]⟩

theorem encoded_bell (J : Matrix (Fin n) (Fin d) ℂ) (s : ℝ) :
    encode ((J.map star) ⊗ₖ J) (bellDensity (1 : Physical d) s) = bellDensity (J * Jᴴ) s := by
  have h : ((J.map star) ⊗ₖ J) *ᵥ (1 : Physical d).vec = (J * Jᴴ).vec := by
    have hv := Matrix.kronecker_mulVec_vec J (1 : Physical d) (J.map star)
    rw [Matrix.mul_one] at hv
    exact hv
  simp only [encode, bellDensity, Matrix.mul_smul, Matrix.smul_mul, pureOuter,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, h]

theorem logical_label_bounds (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (c : ℝ)
    (bound : knillLaflammeDefect (fun i => (U i : Physical n) * J) ≤ c) (hc : c ≤ 1)
    (hk : 2 ≤ k) (hr : 1/(k : ℝ) ≤ (d : ℝ)/n) :
    (∀ (ρ : Physical d), ρ.PosSemidef → ρ.trace = 1 →
      let B := labelChannel (fun i => (U i : Physical n)) (J * Jᴴ) (encode J ρ)
      ∃ hB : B.PosSemidef, Real.log k - QECSpectrum.g (-c)/k ≤ vonNeumannEntropy B hB.1) ∧
    (let B := labelTensor (fun i => (U i : Physical n)) (J * Jᴴ)
       (encode ((J.map star) ⊗ₖ J) (bellDensity (1 : Physical d) d))
     ∃ hB : B.PosSemidef, vonNeumannEntropy B hB.1 ≤
       2 * Real.log k - QECNumbers.binaryD ((d : ℝ)/n) (1/k)/k) := by
  have hE (i : Fin k) : ((U i : Physical n) * J)ᴴ * ((U i : Physical n) * J) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]
  constructor
  · intro ρ hp ht
    obtain ⟨h₁,h₂⟩ := encode_state J hJ ρ hp ht
    obtain ⟨hB,_,_,hl⟩ := label_channel_one_use U J hJ (deviation_le_defect_sq _ hE) _ h₁ h₂
    exact ⟨hB, hl c (Real.sqrt_nonneg _) bound hc⟩
  · dsimp only
    rw [encoded_bell]
    have hh : (J * Jᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self J
    have hpp : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
    have ht : (J * Jᴴ).trace = ((d : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm, hJ]; simp
    simpa [QECNumbers.binaryD] using label_bell_upper (fun i => (U i : Physical n))
      (fun i => Unitary.coe_star_mul_self (U i)) (J * Jᴴ) hh hpp
      (d := (d : ℝ)) (by exact_mod_cast NeZero.pos d) ht (by simpa using NeZero.pos n)
      (by simpa using hk) (by simpa using hr)

theorem logical_dimensions : 45 + 2 * 17 = 79 := by decide
#print axioms encoded_bell
#print axioms logical_label_bounds
end
end QECC.Logical
