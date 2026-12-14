import FiveQubit.State

/-!
# Entropy of a uniformly flagged state

The output index is the classical flag followed by the quantum position.
The proof diagonalizes each block separately and uses characteristic
polynomials to avoid choosing a global ordering of eigenvalues.
-/

open Matrix Finset Real
open scoped ComplexOrder
noncomputable section

namespace FiveQubit.State

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- A list of eigenvalues in any order suffices for entropy. -/
theorem entropy_of_diagonalization (ρ : State I) (U : Matrix I I ℂ) (d : I → ℝ)
    (hU : Uᴴ * U = 1) (hρ : ρ.mat = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    ρ.entropy = ∑ i, negMulLog (d i) := by
  have h : ρ.mat.charpoly.roots = univ.val.map (fun i => (d i : ℂ)) := by
    rw [hρ, charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul, charpoly_diagonal,
      Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [ρ.psd.isHermitian.roots_charpoly_eq_eigenvalues] at h
  have hm := congrArg (Multiset.map (fun z : ℂ => negMulLog z.re)) h
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hm
  exact congrArg Multiset.sum hm

private def blocks (M : T → Matrix I I ℂ) : Matrix (T × I) (T × I) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0

omit [DecidableEq I] in
private lemma blocks_mul (A B : T → Matrix I I ℂ) :
    blocks A * blocks B = blocks (fun t => A t * B t) := by
  ext ⟨t,i⟩ ⟨u,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blocks, Matrix.of_apply]
  rw [sum_eq_single t]
  · by_cases h : t = u <;> simp [h]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

omit [Fintype I] [Fintype T] [DecidableEq I] in
private lemma blocks_adjoint (A : T → Matrix I I ℂ) :
    (blocks A)ᴴ = blocks (fun t => (A t)ᴴ) := by
  ext ⟨t,i⟩ ⟨u,j⟩
  by_cases h : t = u
  · subst u; simp [blocks]
  · simp [blocks,h,Ne.symm h]

omit [Fintype I] [Fintype T] in
private lemma blocks_one :
    blocks (fun _ : T => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨t,i⟩ ⟨u,j⟩
  by_cases h : t = u <;> simp [blocks, Matrix.one_apply, h]

omit [Fintype I] [Fintype T] in
private lemma blocks_diagonal (d : T × I → ℝ) :
    diagonal (fun x => (d x : ℂ)) =
    blocks (fun t => diagonal (fun i => (d (t,i) : ℂ))) := by
  ext ⟨t,i⟩ ⟨u,j⟩
  by_cases h : t = u <;> simp [blocks, Matrix.diagonal_apply, h]

private def bases (s : T → State I) (t : T) : Matrix I I ℂ :=
  (s t).psd.isHermitian.eigenvectorUnitary

private lemma bases_isometry (s : T → State I) :
    (blocks (bases s))ᴴ * blocks (bases s) = 1 := by
  have h (t : T) : (bases s t)ᴴ * bases s t = 1 :=
    ((s t).psd.isHermitian.eigenvectorUnitary).property.1
  rw [blocks_adjoint, blocks_mul]
  simp only [h, blocks_one]

private def scaledspec (s : T → State I) (x : T × I) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * (s x.1).eig x.2

private def flaggedMat (s : T → State I) : Matrix (T × I) (T × I) ℂ :=
  blocks fun t => (Fintype.card T : ℝ)⁻¹ • (s t).mat

private lemma flagged_diag (s : T → State I) :
    flaggedMat s = blocks (bases s) * diagonal (fun i => (scaledspec s i : ℂ)) *
      (blocks (bases s))ᴴ := by
  rw [blocks_diagonal, blocks_adjoint, blocks_mul, blocks_mul]
  apply congrArg blocks
  funext t
  have h : (s t).mat = bases s t * diagonal (fun i => ((s t).eig i : ℂ)) *
      (bases s t)ᴴ := by
    conv_lhs => rw [(s t).psd.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  rw [h, ← smul_mul_assoc, ← mul_smul_comm]
  have hd : (Fintype.card T : ℝ)⁻¹ • diagonal (fun i => ((s t).eig i : ℂ)) =
      diagonal (fun i => (scaledspec s (t,i) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, scaledspec, Complex.real_smul]
  rw [hd]

variable [Nonempty T]

/-- The density matrix obtained by adjoining a uniform flag to a family of states. -/
def flagged (s : T → State I) : State (T × I) where
  mat := flaggedMat s
  psd := by
    rw [flagged_diag]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply posSemidef_diagonal_iff.mpr
    intro i
    apply Complex.zero_le_real.mpr
    unfold scaledspec
    exact mul_nonneg (by positivity) ((s i.1).eig_nonneg i.2)
  tr_one := by
    simp only [trace, Fintype.sum_prod_type, diag_apply, flaggedMat, blocks, of_apply,
      ite_true, Matrix.smul_apply, ← Finset.smul_sum]
    have h (t : T) : ∑ i, (s t).mat i i = 1 := (s t).tr_one
    simp only [h, sum_const, card_univ, nsmul_eq_mul, Complex.real_smul, mul_one]
    push_cast
    have hc : (Fintype.card T : ℂ) ≠ 0 := by positivity
    field_simp

theorem flagged_apply (s : T → State I) (t t' : T) (i j : I) :
    (flagged s).mat (t,i) (t',j) =
      if t = t' then (Fintype.card T : ℝ)⁻¹ • (s t).mat i j else 0 := rfl

theorem entropy_flagged (s : T → State I) :
    (flagged s).entropy = log (Fintype.card T) +
      (Fintype.card T : ℝ)⁻¹ * ∑ t, (s t).entropy := by
  rw [entropy_of_diagonalization _ _ _ (bases_isometry s) (flagged_diag s),
    Fintype.sum_prod_type]
  simp only [scaledspec, negMulLog_mul, sum_add_distrib, ← sum_mul, eig_sum,
    one_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  unfold entropy
  congr 1
  simp only [negMulLog_def, log_inv, neg_mul_neg]
  have hc : (Fintype.card T : ℝ) ≠ 0 := by positivity
  field_simp

/-- Averaging the conditional outputs commutes with adding a uniform flag. -/
theorem blend_flagged {J : Type} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (s : J → T → State I) :
    blend p hp h1 (fun j => flagged (s j)) =
      flagged (fun t => blend p hp h1 (fun j => s j t)) := by
  apply State.ext
  ext ⟨t,i⟩ ⟨u,k⟩
  change (∑ j, p j • (flagged (s j)).mat) (t,i) (u,k) = _
  rw [flagged_apply]
  by_cases h : t = u
  · subst u
    simp only [Matrix.sum_apply, Matrix.smul_apply, flagged_apply, ite_true, blend,
      Finset.smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _
  · simp [Matrix.sum_apply, flagged_apply, h]

end FiveQubit.State
