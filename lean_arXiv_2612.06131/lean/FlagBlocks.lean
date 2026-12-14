import MatrixExtension
import QICLean.Analysis.MatrixSqrt

/-! Positive diagonal blocks of arbitrary joint inputs to the twirling extension.
The input basis uses the dependent-pair notation (label, data coordinate).
The normalized state on a zero-weight block can be chosen arbitrarily. -/
namespace QECShor.MatrixExtension
open Matrix Finset
open scoped ComplexOrder Matrix
noncomputable section
variable {Z : Type} [Fintype Z] [DecidableEq Z] {d N : ℕ}
abbrev Joint (Z : Type) [Fintype Z] (d : ℕ) :=
  {A : Matrix (Σ _ : Z, Fin d) (Σ _ : Z, Fin d) ℂ // A.PosSemidef ∧ A.trace = 1}
def block (a : Joint Z d) (z : Z) : Mat d :=
  a.val.submatrix (fun i : Fin d => (⟨z,i⟩ : Σ _ : Z, Fin d))
    (fun i : Fin d => (⟨z,i⟩ : Σ _ : Z, Fin d))

theorem normalizeBlock (B : Mat d) (hB : B.PosSemidef) (fallback : State d) :
    ∃ b : State d, (B.trace.re : ℂ) • b.val = B := by
  have hreal : (B.trace.re : ℂ) = B.trace := by
    apply Complex.ext <;> simp [((Complex.nonneg_iff.mp hB.trace_nonneg).2)]
  by_cases hz : B.trace = 0
  · refine ⟨fallback, ?_⟩
    rw [hreal, hz, zero_smul, hB.trace_eq_zero_iff.mp hz]
  · let b := (B.trace)⁻¹ • B
    refine ⟨⟨b, hB.smul (inv_nonneg.mpr hB.trace_nonneg), ?_⟩, ?_⟩
    · simp [b, Matrix.trace_smul, hz]
    · change (B.trace.re : ℂ) • b = B
      simp [b, hreal, smul_smul, hz]

def measureWeights (a : Joint Z d) : Probability Z where
  p z := (block a z).trace.re
  nonneg z := (Complex.nonneg_iff.mp ((a.property.1.submatrix (Sigma.mk z)).trace_nonneg)).1
  total := by
    have ht : ∑ z, (block a z).trace = a.val.trace := by
      simp [block, Matrix.trace, Matrix.diag, Fintype.sum_sigma]
    rw [← Complex.re_sum, ht, a.property.2]
    rfl

def measured (a : Joint Z d) (fallback : State d) : Flagged Z (State d) :=
  ⟨measureWeights a, fun z => (normalizeBlock _ (a.property.1.submatrix (Sigma.mk z)) fallback).choose⟩

def prepare (a : Flagged Z (State d)) : Joint Z d :=
  ⟨Matrix.blockDiagonal' (fun z => (a.weights.p z : ℂ) • (a.conditional z).val),
    Matrix.PosSemidef.blockDiagonal' _ (fun z => (a.conditional z).property.1.smul
      (show 0 ≤ (a.weights.p z : ℂ) by exact_mod_cast a.weights.nonneg z)),
    by
      simp only [Matrix.trace_blockDiagonal', Matrix.trace_smul, (a.conditional _).property.2,
        smul_eq_mul, mul_one]
      exact_mod_cast a.weights.total⟩

theorem block_prepare (a : Flagged Z (State d)) (z : Z) :
    block (prepare a) z = (a.weights.p z : ℂ) • (a.conditional z).val := by
  ext i j
  simp [prepare, block, Matrix.blockDiagonal']

def stateMap (F : Mat d →ₗ[ℂ] Mat N) (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1)
    (a : State d) : State N := ⟨F a.val, hF a⟩

def raw (F : Mat d →ₗ[ℂ] Mat N) (U : Z → unitary (Mat N)) (a : Joint Z d) : Mat N :=
  ∑ z, (U z : Mat N) * F (block a z) * (U z : Mat N)ᴴ

omit [DecidableEq Z] in
theorem raw_eq_extension (F : Mat d →ₗ[ℂ] Mat N) (U : Z → unitary (Mat N))
    (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1)
    (a : Joint Z d) (f : Flagged Z (State d))
    (hf : ∀ z, (f.weights.p z : ℂ) • (f.conditional z).val = block a z) :
    raw F U a = (extension (@mixState N) (fun z => rotate (U z)) (stateMap F hF) f).val := by
  change (∑ z, _) = ∑ z, f.weights.p z • _
  apply Finset.sum_congr rfl
  intro z _
  rw [← hf z, map_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

def physical (F : Mat d →ₗ[ℂ] Mat N) (U : Z → unitary (Mat N))
    (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1)
    (fallback : State d) (a : Joint Z d) : State N :=
  ⟨raw F U a, by
    rw [raw_eq_extension F U hF a (measured a fallback) (fun z =>
      (normalizeBlock _ (a.property.1.submatrix (Sigma.mk z)) fallback).choose_spec)]
    exact (extension (@mixState N) (fun z => rotate (U z)) (stateMap F hF)
      (measured a fallback)).property⟩

/-- Equal output ranges give identical optimized ensemble Holevo information. -/
theorem chi_of_range {X X' Y : Type} (S : Y → ℝ) (mix : Mix Y) (F : X → Y) (G : X' → Y)
    (hg : Set.range F = Set.range G) : chi S @mix F = chi S @mix G := by
  unfold chi
  congr 1
  have liftSignals {A B : Type} (f : A → Y) (g : B → Y) (h : Set.range f ⊆ Set.range g) :
      Set.range (information S @mix f) ⊆ Set.range (information S @mix g) := by
    rintro _ ⟨e,rfl⟩
    have lift (i : e.label) : ∃ x, g x = f (e.states i) := h ⟨_, rfl⟩
    refine ⟨⟨e.label, e.finite, e.w, fun i => (lift i).choose⟩, ?_⟩
    change S (mix e.w (fun i => g ((lift i).choose))) -
      ∑ i, e.w.p i * S (g ((lift i).choose)) = _
    simp_rw [(lift _).choose_spec]
    rfl
  exact Set.Subset.antisymm (liftSignals F G hg.le) (liftSignals G F hg.ge)

/-- Shor's extension for actual joint density matrices and its displayed
block formula. A trace-preserving positive map suffices on this domain. -/
theorem shor_extension [Nonempty Z] (hN : 0 < N) (fallback : State d)
    (F : Mat d →ₗ[ℂ] Mat N) (U : Z → unitary (Mat N))
    (hF : ∀ a : State d, (F a.val).PosSemidef ∧ (F a.val).trace = 1)
    (htwirl : ∀ a : State N, (mixState (uniform Z) (fun z => rotate (U z) a)).val = mixedMat N) :
    chi S (@mixState N) (physical F U hF fallback) =
      Real.log N - sInf (Set.range (S ∘ stateMap F hF)) := by
  let : Nonempty (State d) := ⟨fallback⟩
  refine (chi_of_range S (@mixState N) _ _ ?_).trans (extension_chi_matrix hN (stateMap F hF) U htwirl)
  apply Set.Subset.antisymm
  · rintro _ ⟨a,rfl⟩
    refine ⟨measured a fallback, Subtype.ext ?_⟩
    exact (raw_eq_extension F U hF a _ (fun z =>
      (normalizeBlock _ (a.property.1.submatrix (Sigma.mk z)) fallback).choose_spec)).symm
  · rintro _ ⟨f,rfl⟩
    exact ⟨prepare f, Subtype.ext (raw_eq_extension F U hF _ f (fun z => (block_prepare f z).symm))⟩

#print axioms shor_extension
end
end QECShor.MatrixExtension
