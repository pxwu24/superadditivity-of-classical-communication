import SingleChannel

/-! Channel of the Letter, using the columns of an isometry as an
orthonormal basis of the code. Its projection is `J * Jᴴ`. -/
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder BigOperators
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {n d : ℕ} [NeZero n] [NeZero d]

def projectedChannel (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (ρ : Physical n) : Physical n :=
  let P := J * Jᴴ
  (Fintype.card κ : ℝ)⁻¹ • (∑ i, (U i : Physical n) * (P * ρ * P) * (U i : Physical n)ᴴ) +
    (((1-P)*ρ).trace).re • uniformMat n

private theorem code_trace_split (J : Matrix (Fin n) (Fin d) ℂ) (ρ : Physical n)
    (ht : ρ.trace = 1) :
    (((1-J*Jᴴ)*ρ).trace).re = 1 - (Jᴴ*ρ*J).trace.re := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht,
    Matrix.trace_mul_cycle Jᴴ ρ J, Complex.sub_re, Complex.one_re]

theorem compression_trace_le_one (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ * J = 1)
    (ρ : Physical n) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (Jᴴ*ρ*J).trace.re ≤ 1 := by
  let P := J * Jᴴ
  have hP : P * P = P := by
    change (J*Jᴴ)*(J*Jᴴ) = J*Jᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hK : (1-P) * (1-P) = 1-P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hP]
  have hH : (1-P).IsHermitian := Matrix.isHermitian_one.sub (Matrix.posSemidef_self_mul_conjTranspose J).isHermitian
  have hR := hρ.conjTranspose_mul_mul_same (1-P)
  rw [hH.eq] at hR
  have hRtr := Complex.nonneg_iff.mp hR.trace_nonneg
  rw [Matrix.trace_mul_cycle, hK] at hRtr
  have ht₂ := code_trace_split J ρ ht
  change (((1-P)*ρ).trace).re = _ at ht₂
  linarith [hRtr.1]

private theorem codeChannel_eq (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (ρ : Physical n) (ht : ρ.trace = 1) :
    projectedChannel U J ρ = withRejection (fun i => (U i : Physical n) * J) (Jᴴ*ρ*J) := by
  simp [projectedChannel, withRejection, accepted, code_trace_split J ρ ht, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

private theorem restrict_isometry (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (i : κ) : ((U i : Physical n) * J)ᴴ * ((U i : Physical n) * J) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
    ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]

theorem projectedChannel_density (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) (ρ : Physical n) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (projectedChannel U J ρ).PosSemidef ∧ (projectedChannel U J ρ).trace = 1 := by
  rw [codeChannel_eq U J ρ ht]
  exact withRejection_density _ (restrict_isometry U J hJ) _ (hρ.conjTranspose_mul_mul_same J)
    (compression_trace_le_one J hJ ρ hρ ht)

/-- The two one-use estimates on every physical density input, including those
with zero acceptance. The defect bound is quantified over the unit vectors
in the code basis and `C` can be any valid upper bound. -/
theorem projected_channel_one_use (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) {C : ℝ}
    (hdefect : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 →
      let V := errorVectors (fun i => (U i : Physical n) * J) x
      ∑ i, rowOverlap (Vᴴ * V) i ≤ C^2)
    (ρ : Physical n) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : (projectedChannel U J ρ).IsHermitian) :
    Real.log (Fintype.card κ) - Real.log (1 + C^2/Fintype.card κ) ≤ vonNeumannEntropy _ h ∧
    ∀ c : ℝ, 0 ≤ C → C ≤ c → c ≤ 1 →
      Real.log (Fintype.card κ) - QECSpectrum.g (-c)/Fintype.card κ ≤ vonNeumannEntropy _ h := by
  have heq := codeChannel_eq U J ρ ht
  have hh := heq ▸ h
  have hS := vonNeumannEntropy_congr heq h hh
  rw [hS]
  exact one_use_with_rejection _ (restrict_isometry U J hJ) hdefect _ (hρ.conjTranspose_mul_mul_same J)
    (compression_trace_le_one J hJ ρ hρ ht) hh

#print axioms projected_channel_one_use

/-- The infimum over the von Neumann entropies of all density outputs of
the measured and replaced channel. -/
def projectedMinimum (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) : ℝ := sInf (Set.range fun σ : {A : Physical n // A.PosSemidef ∧ A.trace = 1} =>
      vonNeumannEntropy (projectedChannel U J σ.val)
        (projectedChannel_density U J hJ σ.val σ.property.1 σ.property.2).1.isHermitian)

/-- The one-use part of Theorem 1 as a statement about the actual minimum
output entropy. -/
theorem projected_minimum_bounds (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) {C : ℝ}
    (hdefect : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 →
      let V := errorVectors (fun i => (U i : Physical n) * J) x
      ∑ i, rowOverlap (Vᴴ * V) i ≤ C^2) :
    Real.log (Fintype.card κ) - Real.log (1 + C^2/Fintype.card κ) ≤ projectedMinimum U J hJ ∧
    ∀ c : ℝ, 0 ≤ C → C ≤ c → c ≤ 1 →
      Real.log (Fintype.card κ) - QECSpectrum.g (-c)/Fintype.card κ ≤ projectedMinimum U J hJ := by
  let hstate : Nonempty {A : Physical n // A.PosSemidef ∧ A.trace = 1} :=
    ⟨⟨uniformMat n, uniform_density⟩⟩
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨σ, rfl⟩
    exact (projected_channel_one_use U J hJ hdefect _ σ.property.1 σ.property.2 _).1
  · intro c hC hCc hc
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨σ, rfl⟩
    exact (projected_channel_one_use U J hJ hdefect _ σ.property.1 σ.property.2 _).2 c hC hCc hc

#print axioms projected_minimum_bounds

end QECVerification
