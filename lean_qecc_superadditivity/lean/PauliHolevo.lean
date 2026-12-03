import FlagBlocks
import Pauli

namespace QECPauli
open QECShor QECShor.MatrixExtension Matrix Finset
open scoped ComplexOrder Matrix
noncomputable section

def bitEquiv (b : ℕ) : Bits b ≃ Fin (2^b) :=
  Fintype.equivFinOfCardEq (by simp [Bits, Fintype.card_pi])

def W (b : ℕ) (z : Bits b × Bits b) : unitary (Mat (2^b)) :=
  let φ := Matrix.reindexStarAlgHom (bitEquiv b)
  ⟨φ (pauli z.1 z.2), by
    obtain ⟨h₁,h₂⟩ := pauli_unitary z.1 z.2
    exact ⟨by rw [← map_star, ← map_mul, h₁, map_one],
           by rw [← map_star, ← map_mul, h₂, map_one]⟩⟩

theorem qubitTwirl (b : ℕ) (a : State (2^b)) :
    (mixState (uniform (Bits b × Bits b)) (fun z => rotate (W b z) a)).val = mixedMat (2^b) := by
  let e := bitEquiv b
  let φ := Matrix.reindexStarAlgHom e
  let A := a.val.submatrix e e
  have hA : φ A = a.val := by ext i j; simp [φ, A]
  have htr : A.trace = 1 := by
    rw [← a.property.2]
    exact Equiv.sum_comp e (fun i => a.val i i)
  have h := congrArg φ (twirl A)
  rw [htr, mul_one] at h
  simp only [map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hA,
    map_smul, map_one] at h
  have hc : Fintype.card (Bits b × Bits b) = (2^b)^2 := by
    simp [Bits, Fintype.card_pi, pow_two]
  change (∑ z : Bits b × Bits b, (Fintype.card (Bits b × Bits b) : ℝ)⁻¹ •
    ((W b z : Mat (2^b)) * a.val * (W b z : Mat (2^b))ᴴ)) = _
  rw [← Finset.smul_sum, Fintype.sum_prod_type, hc]
  change _ • (∑ u, ∑ v, φ (pauli u v) * a.val * star (φ (pauli u v))) = _
  rw [h]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mixedMat, Complex.real_smul, pow_succ]
  · simp [mixedMat, hij]

/-- The Shor identity for precisely the qubit Pauli family, with no twirling
hypothesis. The input is a density matrix on the joint flag and data system. -/
theorem pauli_extension_chi (b : ℕ) {d : ℕ} (fallback : State d)
    (F : Mat d →ₗ[ℂ] Mat (2^b))
    (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1) :
    chi S (@mixState (2^b)) (physical F (W b) hF fallback) =
      Real.log ((2^b : ℕ) : ℝ) - sInf (Set.range (S ∘ stateMap F hF)) :=
  shor_extension (by positivity) fallback F _ hF (qubitTwirl b)

/-- Qubit counts for the physical-output and label-output extensions. -/
theorem dimensions :
    Fintype.card ((Bits 50 × Bits 50) × Bits 50) = 2^150 ∧
    Fintype.card ((Bits 17 × Bits 17) × Bits 50) = 2^84 := by
  simp [Bits, Fintype.card_pi]

#print axioms pauli_extension_chi
#print axioms dimensions
end
end QECPauli
