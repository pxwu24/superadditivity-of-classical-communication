import FlagTensor

/-! The Shor identity with the physically separate Pauli flags of two
uses. The output is indexed by the paired computational bases. -/
namespace QECShor.FlagTensor
open Matrix Finset QECShor.MatrixExtension QECPauli
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

abbrev PairFlags (b c : ℕ) := (Bits b × Bits b) × (Bits c × Bits c)
abbrev PairBits (b c : ℕ) := Bits b × Bits c
def pairedBasis (b c : ℕ) : PairBits b c ≃ Fin (2^(b+c)) :=
  Fintype.equivFinOfCardEq (by simp [PairBits, Bits, Fintype.card_pi, pow_add])
def pairedMatrix {b c : ℕ} (z : PairFlags b c) : Sq (PairBits b c) :=
  pauli z.1.1 z.1.2 ⊗ₖ pauli z.2.1 z.2.2
def pairedRotation (b c : ℕ) (z : PairFlags b c) : unitary (Mat (2^(b+c))) :=
  let φ := Matrix.reindexStarAlgHom (pairedBasis b c)
  let U := pauli z.1.1 z.1.2
  let V := pauli z.2.1 z.2.2
  have hu := (pauli_unitary z.1.1 z.1.2).2
  have hv := (pauli_unitary z.2.1 z.2.2).2
  have h : (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    change (U * star U) ⊗ₖ (V * star V) = _
    rw [hu, hv, Matrix.one_kronecker_one]
  ⟨φ (pairedMatrix z), Matrix.mem_unitaryGroup_iff.mpr (by
    change φ (U ⊗ₖ V) * star (φ (U ⊗ₖ V)) = 1
    rw [← map_star, ← map_mul, show (U ⊗ₖ V) * star (U ⊗ₖ V) = 1 from h, map_one])⟩

set_option maxHeartbeats 800000 in
theorem pairedTwirl (b c : ℕ) (a : State (2^(b+c))) :
    (mixState (uniform (PairFlags b c)) (fun z => rotate (pairedRotation b c z) a)).val =
      mixedMat (2^(b+c)) := by
  let e := pairedBasis b c
  let φ := Matrix.reindexStarAlgHom e
  let A := a.val.submatrix e e
  have hA : φ A = a.val := by ext i j; simp [φ,A]
  have ht : A.trace = 1 := (Equiv.sum_comp e (fun i => a.val i i)).trans a.property.2
  have h := congrArg φ (pauli_pair_twirl A)
  dsimp only at h
  rw [ht, mul_one, ← pow_add] at h
  simp only [map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hA, map_smul, map_one] at h
  have hc : Fintype.card (PairFlags b c) = (2^(b+c))^2 := by
    simp [PairFlags, Bits, Fintype.card_pi, pow_add, pow_two]; ring
  change (∑ z : PairFlags b c, (Fintype.card (PairFlags b c) : ℝ)⁻¹ •
    ((pairedRotation b c z : Mat (2^(b+c))) * a.val * (pairedRotation b c z : Mat (2^(b+c)))ᴴ)) = _
  rw [← Finset.smul_sum, hc, Fintype.sum_prod_type]
  change _ • (∑ z : Bits b × Bits b, ∑ w : Bits c × Bits c, φ (pauli z.1 z.2 ⊗ₖ pauli w.1 w.2) * a.val *
    star (φ (pauli z.1 z.2 ⊗ₖ pauli w.1 w.2))) = _
  rw [h]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [mixedMat, Complex.real_smul, pow_succ]
  · simp [mixedMat,hij]

theorem paired_extension_chi (b c : ℕ) {d : ℕ} (fallback : State d)
    (F : Mat d →ₗ[ℂ] Mat (2^(b+c)))
    (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1) :
    chi S (@mixState (2^(b+c))) (physical F (pairedRotation b c) hF fallback) =
      Real.log ((2^b : ℕ) : ℝ) + Real.log ((2^c : ℕ) : ℝ) -
        sInf (Set.range (S ∘ stateMap F hF)) := by
  rw [shor_extension (by positivity) fallback F _ hF (pairedTwirl b c)]
  simp [pow_add, Real.log_mul]

#print axioms paired_extension_chi
end
end QECShor.FlagTensor
