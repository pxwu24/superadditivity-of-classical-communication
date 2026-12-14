import TensorLabelOutput
import SingleProjected
import MatrixExtension

/-! One-use entropy bounds on **all** inputs to the label-output formula. -/
open scoped Matrix ComplexOrder BigOperators
open Matrix Finset
namespace QECC.LabelOutput
open QECC.Tensor QECVerification
noncomputable section
variable {k n d : ℕ} [NeZero k] [NeZero n] [NeZero d]

/-- Accepted part in an orthonormal basis for the code. -/
def codeLabelMap (E : Fin k → Matrix (Fin n) (Fin d) ℂ) : Physical d →ₗ[ℝ] Physical k where
  toFun A := (k : ℝ)⁻¹ • Matrix.of (fun i j => (E i * A * (E j)ᴴ).trace)
  map_add' A B := by
    ext i j
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.smul_apply, smul_add]
  map_smul' t A := by
    ext i j
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_apply, mul_left_comm]

private theorem pure_label_spectrum (E : Fin k → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (x : Fin d → ℂ) (hx : star x ⬝ᵥ x = 1) :
    let V := errorVectors E x
    let B := codeLabelMap E (pureOuter x)
    ∃ hB : B.PosSemidef, B.trace = 1 ∧ ∃ z : Fin k → ℝ,
      (∀ i, 0 ≤ 1 + z i) ∧ (∑ i, z i = 0) ∧
      (∑ i, z i ^ 2 = ∑ i, rowOverlap (Vᴴ * V) i) ∧
      vonNeumannEntropy B hB.1 = ∑ i, Real.negMulLog ((1+z i)/k) := by
  let V := errorVectors E x
  let B := codeLabelMap E (pureOuter x)
  let G := (k:ℝ)⁻¹ • (Vᴴ * V)
  have hw : (0:ℝ) ≤ (k:ℝ)⁻¹ := by positivity
  have hG : G.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self V).smul hw
  have hBE : B = G.map (starRingEnd ℂ) := by
    ext i j
    simp only [B, codeLabelMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
      Matrix.of_apply, pureOuter, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
      Matrix.trace_vecMulVec, G, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V, errorVectors, Complex.real_smul, map_mul, Complex.conj_ofReal, dotProduct,
      Pi.star_apply, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hBT : B = Gᵀ := hBE.trans (isHermitian_map_conj_eq_transpose hG.1)
  have hB : B.PosSemidef := hBT ▸ hG.transpose
  have hdiag (i : Fin k) : (Vᴴ * V) i i = 1 := by
    change star (E i *ᵥ x) ⬝ᵥ (E i *ᵥ x) = 1
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hE, one_mulVec, hx]
  have htr : B.trace = 1 := by
    rw [hBT, Matrix.trace_transpose, Matrix.trace_smul]
    simp [Matrix.trace, Matrix.diag, hdiag, Complex.real_smul, NeZero.ne k]
  obtain ⟨z,hz,hs,hdv,he⟩ := codeword_spectrum V hdiag
  simp only [Fintype.card_fin] at he
  refine ⟨hB,htr,z,hz,hs,hdv,?_⟩
  have hm := same_marginal_entropy V hw
  have he' := he ((Matrix.posSemidef_self_mul_conjTranspose V).smul hw).1
  simpa only [Fintype.card_fin] using
    (vonNeumannEntropy_congr hBE hB.1 _).trans (hm.symm.trans (by simpa using he'))

/-- A floor on every accepted unit-vector output extends through a subnormalized
positive code matrix and the maximally mixed replacement. -/
private theorem label_floor (E : Fin k → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) {b : ℝ}
    (hfloor : ∀ x : Fin d → ℂ, star x ⬝ᵥ x=1 → ∀ h,
      b ≤ vonNeumannEntropy (codeLabelMap E (pureOuter x)) h)
    (A : Physical d) (hA : A.PosSemidef) (ht : A.trace.re ≤ 1) :
    let B := codeLabelMap E A + (1-A.trace.re) • uniformMat k
    ∃ hB : B.PosSemidef, B.trace=1 ∧ b ≤ vonNeumannEntropy B hB.1 := by
  classical
  let x (j : Fin d) := fun a => hA.1.eigenvectorUnitary a j
  have hx (j : Fin d) : star (x j) ⬝ᵥ x j=1 := by
    have hh := congrArg (fun M : Physical d => M j j) (Unitary.coe_star_mul_self hA.1.eigenvectorUnitary)
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, x, dotProduct] using hh
  let p := hA.1.eigenvalues
  let w (j : Option (Fin d)) := j.elim (1-A.trace.re) p
  let Y (j : Option (Fin d)) : Physical k := j.elim (uniformMat k) (fun i => codeLabelMap E (pureOuter (x i)))
  have hYi (i : Fin d) : (Y (some i)).PosSemidef ∧ (Y (some i)).trace=1 := by
    obtain ⟨h,htr,_⟩ := pure_label_spectrum E hE (x i) (hx i)
    exact ⟨h,htr⟩
  have hY (j) : (Y j).PosSemidef ∧ (Y j).trace=1 := by
    cases j with
    | none => exact uniform_density
    | some i => exact hYi i
  have hlog : b ≤ Real.log k :=
    (hfloor _ (hx 0) (hYi 0).1.1).trans (vonNeumannEntropy_le_log_dim (hYi 0) (Nat.pos_of_ne_zero (NeZero.ne k)))
  have hw (j) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr ht
    | some i => exact hA.eigenvalues_nonneg i
  have hsum : ∑ i, p i = A.trace.re := by
    simpa [p, Complex.re_sum] using (congrArg Complex.re hA.1.trace_eq_sum_eigenvalues).symm
  have hw1 : ∑ j, w j = 1 := by simp [w, Fintype.sum_option, hsum]
  have hmix : OneCoherent.averageMatrix w Y = codeLabelMap E A + (1-A.trace.re) • uniformMat k := by
    simp only [OneCoherent.averageMatrix, Fintype.sum_option, w, Y, Option.elim]
    rw [add_comm]
    congr 1
    have hdec : A = ∑ i, p i • pureOuter (x i) := by
      refine hA.eq_sum_eigenvalue_smul_eigenprojector.trans ?_
      apply Finset.sum_congr rfl
      intro i _
      ext a b
      simp [p, x, pureOuter, Matrix.vecMulVec_apply, Complex.real_smul]
    conv_rhs => rw [hdec]
    simp
  have hypos := OneCoherent.averageMatrix_posSemidef w Y hw (fun j => (hY j).1)
  have hytr := OneCoherent.averageMatrix_trace_one w Y hw1 (fun j => (hY j).2)
  have hyfloor (j) : b ≤ vonNeumannEntropy (Y j) (hY j).1.1 := by
    cases j with
    | none =>
      exact hlog.trans_eq (QECShor.MatrixExtension.mixed_entropy (Nat.pos_of_ne_zero (NeZero.ne k))
        ⟨uniformMat k,uniform_density⟩ rfl).symm
    | some i => exact hfloor _ (hx i) _
  have hc := OneCoherent.entropy_concave_fin w Y hw hw1 (fun j => (hY j).1) (fun j => (hY j).2)
  have hlo := Finset.sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hyfloor j) (hw j))
  rw [← Finset.sum_mul, hw1, one_mul] at hlo
  rw [← hmix]
  exact ⟨hypos,hytr,hlo.trans hc⟩

theorem label_channel_one_use (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) {C : ℝ}
    (hdefect : ∀ x : Fin d → ℂ, star x ⬝ᵥ x=1 →
      let V := errorVectors (fun i => (U i : Physical n)*J) x
      ∑ i, rowOverlap (Vᴴ*V) i ≤ C^2)
    (ρ : Physical n) (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    let B := labelChannel (fun i => (U i : Physical n)) (J*Jᴴ) ρ
    ∃ hB : B.PosSemidef, B.trace=1 ∧
      Real.log k - Real.log (1+C^2/k) ≤ vonNeumannEntropy B hB.1 ∧
      ∀ c : ℝ, 0 ≤ C → C ≤ c → c ≤ 1 →
        Real.log k - QECSpectrum.g (-c)/k ≤ vonNeumannEntropy B hB.1 := by
  let E := fun i => (U i : Physical n) * J
  let A := Jᴴ * ρ * J
  have hA : A.PosSemidef := hρ.conjTranspose_mul_mul_same J
  have htr : A.trace.re ≤ 1 := compression_trace_le_one J hJ ρ hρ ht
  have hE (i) : (E i)ᴴ * E i = 1 := by
    dsimp [E]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]
  have him : (((A.trace.re : ℝ) : ℂ)) = A.trace := by
    have hh := (Complex.nonneg_iff.mp hA.trace_nonneg).2
    exact Complex.ext rfl (by simpa using hh)
  have hrtrace : (((1:Physical n)-J*Jᴴ)*ρ).trace = ((1 - A.trace.re : ℝ) : ℂ) := by
    have hcy : A.trace = ((J*Jᴴ)*ρ).trace := Matrix.trace_mul_cycle Jᴴ ρ J
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht, ← hcy,
      Complex.ofReal_sub, Complex.ofReal_one, him]
  have heq : labelChannel (fun i => (U i : Physical n)) (J*Jᴴ) ρ =
      codeLabelMap E A + (1-A.trace.re) • uniformMat k := by
    simp only [labelChannel, hrtrace, Fintype.card_fin, codeLabelMap, LinearMap.coe_mk, AddHom.coe_mk,
      E,A,Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j; simp [uniformMat, Complex.real_smul]
    · simp [uniformMat,hij]
  dsimp only
  rw [heq]
  have hp (x : Fin d → ℂ) (hx : star x ⬝ᵥ x=1) (h) :
      Real.log k - Real.log (1+C^2/k) ≤ vonNeumannEntropy (codeLabelMap E (pureOuter x)) h := by
    obtain ⟨_,_,z,hpos,hs,hdz,hent⟩ := pure_label_spectrum E hE x hx
    rw [hent]
    simpa using QECSpectrum.purity_one_use_spectrum z hpos hs (hdz.le.trans (hdefect x hx))
  obtain ⟨hB,htB,hlo⟩ := label_floor E hE hp A hA htr
  refine ⟨hB,htB,hlo,?_⟩
  intro c hC hCc hc
  apply (label_floor E hE (b := Real.log k - QECSpectrum.g (-c)/k) ?_ A hA htr).choose_spec.2
  intro x hx h
  obtain ⟨_,_,z,_,hs,hdz,hent⟩ := pure_label_spectrum E hE x hx
  rw [hent]
  simpa using QECSpectrum.sharp_one_use_spectrum z hs (hC.trans hCc) hc
    ((hdz.le.trans (hdefect x hx)).trans ((sq_le_sq₀ hC (hC.trans hCc)).mpr hCc))

#print axioms label_channel_one_use
end
end QECC.LabelOutput

