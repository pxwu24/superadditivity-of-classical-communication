import SingleGram
import OneUse
import OneCoherent.Concavity
import QICLean.Algebra.MatrixSpectralDecomp

/-! Entropy of a subnormalized accepted code state and the rejected branch. -/
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {d n : ℕ} [NeZero d] [NeZero n]

abbrev Physical (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Each error is restricted to a basis of the code. -/
def errorVectors (E : κ → Matrix (Fin n) (Fin d) ℂ) (x : Fin d → ℂ) : Matrix (Fin n) κ ℂ :=
  fun a i => (E i *ᵥ x) a

def accepted (E : κ → Matrix (Fin n) (Fin d) ℂ) (A : Physical d) : Physical n :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, E i * A * (E i)ᴴ

def uniformMat (n : ℕ) : Physical n := diagonal (fun _ => (((n : ℝ)⁻¹ : ℝ) : ℂ))

def withRejection (E : κ → Matrix (Fin n) (Fin d) ℂ) (A : Physical d) : Physical n :=
  accepted E A + (1 - A.trace.re) • uniformMat n

omit [Nonempty κ] [DecidableEq κ] [NeZero d] [NeZero n] in
private theorem pure_output (E : κ → Matrix (Fin n) (Fin d) ℂ) (x : Fin d → ℂ) :
    accepted E (vecMulVec x (star x)) =
      (Fintype.card κ : ℝ)⁻¹ • (errorVectors E x * (errorVectors E x)ᴴ) := by
  unfold accepted
  congr 1
  ext a b
  simp [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_apply, Matrix.mul_apply,
    Matrix.sum_apply, conjTranspose_apply, errorVectors]

omit [Fintype κ] [Nonempty κ] [DecidableEq κ] [NeZero d] [NeZero n] in
private theorem errorGram_diag (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (x : Fin d → ℂ) (hx : star x ⬝ᵥ x = 1) (i : κ) :
    ((errorVectors E x)ᴴ * errorVectors E x) i i = 1 := by
  change star (E i *ᵥ x) ⬝ᵥ (E i *ᵥ x) = 1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hE, one_mulVec, hx]

private theorem errorOutput_density (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (x : Fin d → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (accepted E (vecMulVec x (star x))).PosSemidef ∧ (accepted E (vecMulVec x (star x))).trace = 1 := by
  rw [pure_output]
  let V := errorVectors E x
  have hk : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · exact (Matrix.posSemidef_self_mul_conjTranspose V).smul (by positivity : 0 ≤ (Fintype.card κ : ℝ)⁻¹)
  · rw [Matrix.trace_smul, Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.diag, errorGram_diag E hE x hx, Complex.real_smul, hk]

theorem uniform_density : (uniformMat n).PosSemidef ∧ (uniformMat n).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (((n : ℝ)⁻¹ : ℝ) : ℂ)
    exact_mod_cast (by positivity : 0 ≤ (n : ℝ)⁻¹)
  · simp [uniformMat, NeZero.ne n]

private theorem uniform_entropy (h : (uniformMat n).IsHermitian) :
    vonNeumannEntropy (uniformMat n) h = Real.log n := by
  have hh := h.trace_cfc_eq_sum_re Real.negMulLog
  rw [RCLike.re_eq_complex_re, ← Matrix.IsHermitian.cfc_eq] at hh
  unfold vonNeumannEntropy
  rw [← hh, uniformMat, Matrix.cfc_diagonal (fun _ : Fin n => (n:ℝ)⁻¹) Real.negMulLog
    Real.continuous_negMulLog.continuousOn, Matrix.trace_diagonal]
  simp [Real.negMulLog, NeZero.ne n, Complex.log_re]

theorem withRejection_density (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (A : Physical d) (ha : A.PosSemidef)
    (htr : A.trace.re ≤ 1) :
    (withRejection E A).PosSemidef ∧ (withRejection E A).trace = 1 := by
  have hacc : (accepted E A).PosSemidef :=
    (Matrix.posSemidef_sum _ (fun i _ => ha.mul_mul_conjTranspose_same (E i))).smul
      (by positivity : 0 ≤ (Fintype.card κ : ℝ)⁻¹)
  have ht (i) : (E i * A * (E i)ᴴ).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hE, one_mul]
  have hta : (accepted E A).trace = A.trace := by
    simp [accepted, Matrix.trace_smul, Matrix.trace_sum, ht, Complex.real_smul,
      nsmul_eq_mul, ← mul_assoc, Fintype.card_ne_zero]
  have hu := uniform_density (n := n)
  constructor
  · exact hacc.add (hu.1.smul (sub_nonneg.mpr htr))
  · rw [withRejection, Matrix.trace_add, hta, Matrix.trace_smul, hu.2]
    have him := (Complex.nonneg_iff.mp ha.trace_nonneg).2
    apply Complex.ext <;> simp [Complex.real_smul, him.symm]

/-- A one-copy entropy floor on all pure codewords extends to the actual
output for any accepted positive matrix of trace at most one. This includes
zero acceptance, and uses the maximally mixed physical state upon rejection. -/
theorem rejected_entropy_floor (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) {b : ℝ}
    (hpure : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 → ∀ h,
      b ≤ vonNeumannEntropy (accepted E (vecMulVec x (star x))) h)
    (A : Physical d) (ha : A.PosSemidef) (htr : A.trace.re ≤ 1)
    (hres : (withRejection E A).IsHermitian) : b ≤ vonNeumannEntropy (withRejection E A) hres := by
  classical
  let x (j : Fin d) : Fin d → ℂ := fun a => ha.isHermitian.eigenvectorUnitary a j
  have hunit : ∀ j, star (x j) ⬝ᵥ x j = 1 := by
    intro j
    have hh := congrArg (fun M : Physical d => M j j)
      (Unitary.coe_star_mul_self ha.isHermitian.eigenvectorUnitary)
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      x, dotProduct] using hh
  let p := ha.isHermitian.eigenvalues
  let Y (j : Fin d) := accepted E (vecMulVec (x j) (star (x j)))
  have hY (j) := errorOutput_density E hE (x j) (hunit j)
  have hj := hY (0 : Fin d)
  have hb : b ≤ Real.log n := (hpure _ (hunit 0) hj.1.isHermitian).trans
    (vonNeumannEntropy_le_log_dim hj (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hsum : ∑ j, p j = A.trace.re := by
    simpa [p, Complex.re_sum] using (congrArg Complex.re ha.isHermitian.trace_eq_sum_eigenvalues).symm
  let w : Option (Fin d) → ℝ := fun j => j.elim (1 - A.trace.re) p
  let B : Option (Fin d) → Physical n := fun j => j.elim (uniformMat n) Y
  have hw (j) : 0 ≤ w j := by cases j with
    | none => exact sub_nonneg.mpr htr
    | some i => exact ha.eigenvalues_nonneg i
  have hw1 : ∑ j, w j = 1 := by simp [Fintype.sum_option, w, hsum]
  have hB (j) : (B j).PosSemidef ∧ (B j).trace = 1 := by
    cases j with
    | none => exact uniform_density
    | some i => exact hY i
  have hfloor (j) : b ≤ vonNeumannEntropy (B j) (hB j).1.isHermitian := by
    cases j with
    | none => exact hb.trans_eq (uniform_entropy _).symm
    | some i => exact hpure (x i) (hunit i) _
  have hmix : OneCoherent.averageMatrix w B = withRejection E A := by
    simp only [OneCoherent.averageMatrix, Fintype.sum_option, w, B, Option.elim, withRejection]
    rw [add_comm]
    congr 1
    have hdec : A = ∑ j, p j • vecMulVec (x j) (star (x j)) := by
      refine ha.eq_sum_eigenvalue_smul_eigenprojector.trans ?_
      apply Finset.sum_congr rfl
      intro j _
      ext a b
      simp [p, x, Matrix.vecMulVec_apply, Complex.real_smul]
    conv_rhs => rw [hdec]
    unfold Y accepted
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext1 i
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]
  have hc := OneCoherent.entropy_concave_fin w B hw hw1 (fun j => (hB j).1) (fun j => (hB j).2)
  have hle := Finset.sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hfloor j) (hw j)
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  exact (hle.trans hc).trans_eq (vonNeumannEntropy_congr hmix _ _)

/-- Both one-use estimates for the channel with the reject outcome. -/
theorem one_use_with_rejection (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) {C : ℝ}
    (hdefect : ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 →
      ∑ i, rowOverlap ((errorVectors E x)ᴴ * errorVectors E x) i ≤ C^2)
    (A : Physical d) (ha : A.PosSemidef) (htr : A.trace.re ≤ 1)
    (h : (withRejection E A).IsHermitian) :
    Real.log (Fintype.card κ) - Real.log (1 + C^2/Fintype.card κ) ≤ vonNeumannEntropy _ h ∧
    ∀ c : ℝ, 0 ≤ C → C ≤ c → c ≤ 1 →
      Real.log (Fintype.card κ) - QECSpectrum.g (-c)/Fintype.card κ ≤ vonNeumannEntropy _ h := by
  constructor
  · apply rejected_entropy_floor E hE _ A ha htr h
    intro x hx hS
    obtain ⟨z, hpos, hz, hdev, he⟩ := codeword_spectrum (errorVectors E x) (errorGram_diag E hE x hx)
    have hh := (pure_output E x) ▸ hS
    have hH := (vonNeumannEntropy_congr (pure_output E x) hS hh).trans (he hh)
    rw [hH]
    exact QECSpectrum.purity_one_use_spectrum z hpos hz (hdev.le.trans (hdefect x hx))
  · intro c hC hCc hc
    apply rejected_entropy_floor E hE _ A ha htr h
    intro x hx hS
    obtain ⟨z, _, hz, hdev, he⟩ := codeword_spectrum (errorVectors E x) (errorGram_diag E hE x hx)
    have hh := (pure_output E x) ▸ hS
    have hH := (vonNeumannEntropy_congr (pure_output E x) hS hh).trans (he hh)
    rw [hH]
    exact QECSpectrum.sharp_one_use_spectrum z hz (hC.trans hCc) hc
      ((hdev.le.trans (hdefect x hx)).trans ((sq_le_sq₀ hC (hC.trans hCc)).mpr hCc))

#print axioms one_use_with_rejection

end QECVerification
