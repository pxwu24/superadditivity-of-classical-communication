import SingleOrthogonal
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Hilbert–Schmidt duality for the zero-diagonal Gram deviations. -/
open Matrix Finset WithLp
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {d n : ℕ} [NeZero d] [NeZero n]

def flatHS (A : Matrix κ κ ℂ) : EuclideanSpace ℂ (κ × κ) :=
  toLp 2 (fun p => A p.1 p.2)

def offGram (V : Matrix (Fin n) κ ℂ) : Matrix κ κ ℂ :=
  fun i j => if i=j then 0 else (Vᴴ * V) i j

private theorem norm_offGram (E : κ → Matrix (Fin n) (Fin d) ℂ) (x : Fin d → ℂ) :
    ‖flatHS (offGram (errorVectors E x))‖^2 = gramDeviation E x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  let G := (errorVectors E x)ᴴ * errorVectors E x
  rw [← Finset.sum_erase_add univ _ (mem_univ i)]
  simp only [flatHS, ofLp_toLp, offGram, ite_true, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Ne.symm (ne_of_mem_erase hj), Complex.normSq_eq_norm_sq]

private theorem offGram_hermitian (V : Matrix (Fin n) κ ℂ) : (offGram V).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i=j
  · subst j; simp [offGram]
  · simpa [offGram, h, Ne.symm h] using (Matrix.posSemidef_conjTranspose_mul_self V).isHermitian.apply i j

/-- Test matrices are parametrized by their complex conjugates, so their
pairing with the Gram deviation is the usual complex Hilbert–Schmidt inner product. -/
def testOperator (E : κ → Matrix (Fin n) (Fin d) ℂ) (W : Matrix κ κ ℂ) : Physical d :=
  ∑ i, ∑ j, star (W i j) • ((E i)ᴴ * E j)

private theorem test_hermitian (E : κ → Matrix (Fin n) (Fin d) ℂ) (W : Matrix κ κ ℂ)
    (hw : W.IsHermitian) : (testOperator E W).IsHermitian := by
  unfold Matrix.IsHermitian testOperator
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_star,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hw.apply j i]

private theorem test_pairing (E : κ → Matrix (Fin n) (Fin d) ℂ) (W : Matrix κ κ ℂ)
    (hd : ∀ i, W i i = 0) (x : Fin d → ℂ) :
    star x ⬝ᵥ (testOperator E W *ᵥ x) =
      inner ℂ (flatHS W) (flatHS (offGram (errorVectors E x))) := by
  simp only [testOperator, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  conv_rhs => simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, flatHS,
    ofLp_toLp, Fintype.sum_prod_type, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp [hd]
  · simp only [offGram, ite_eq_right h, gram_entry, dotProduct]
    ring

private theorem unit_opNorm_iff (M : Physical d) (hM : M.IsHermitian) (b : ℝ) (hb : 0 ≤ b) :
    ‖M‖ ≤ b ↔ ∀ x : Fin d → ℂ, star x ⬝ᵥ x = 1 → |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ b := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have he (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
      T.rayleighQuotient v = (star (ofLp v) ⬝ᵥ (M *ᵥ ofLp v)).re := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      hv, one_pow, div_one, inner_re_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  constructor
  · intro h x hx
    let v := toLp 2 x
    have hh := @inner_self_eq_norm_sq ℂ _ _ _ _ v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hh
    change (star x ⬝ᵥ x).re = ‖v‖^2 at hh
    rw [hx] at hh
    have hv : ‖v‖ = 1 := by norm_num at hh; nlinarith [norm_nonneg v]
    exact (he v hv ▸ T.rayleighQuotient_le_norm v).trans h
  · intro h
    change ‖T‖ ≤ b
    rw [T.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro v
    by_cases hv : v = 0
    · simpa [hv] using hb
    let r : ℂ := (‖v‖ : ℂ)⁻¹
    have hr : r ≠ 0 := by simp [r, hv]
    have hrv : ‖r • v‖ = 1 := norm_smul_inv_norm hv
    have hunit := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hrv
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hunit
    rw [← T.rayleigh_smul v hr, he _ hrv]
    exact h _ hunit

def admissible (W : Matrix κ κ ℂ) : Prop :=
  W.IsHermitian ∧ (∀ i, W i i = 0) ∧ ‖flatHS W‖ = 1

/-- The two descriptions of the defect have exactly the same nonnegative
upper bounds. -/
theorem defect_dual_bounds (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (b : ℝ) (hb : 0 ≤ b) :
    knillLaflammeDefect E ≤ b ↔ ∀ W, admissible W → ‖testOperator E W‖ ≤ b := by
  constructor
  · intro hc W ⟨hw, hd, hnorm⟩
    apply (unit_opNorm_iff _ (test_hermitian E W hw) b hb).2
    intro x hx
    rw [test_pairing E W hd x]
    let D := offGram (errorVectors E x)
    have h := (norm_offGram E x).le.trans (deviation_le_defect_sq E hE x hx)
    have hn : ‖flatHS D‖ ≤ knillLaflammeDefect E :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h
    apply le_trans (Complex.abs_re_le_norm _)
    calc _ ≤ ‖flatHS W‖ * ‖flatHS D‖ := norm_inner_le_norm _ _
         _ ≤ b := by rw [hnorm, one_mul]; exact hn.trans hc
  · intro hw
    apply (Real.sqrt_le_iff).2 ⟨hb, ?_⟩
    let X := {x : Fin d → ℂ // star x ⬝ᵥ x = 1}
    have : Nonempty X := ⟨⟨Pi.single 0 1, by classical simp [dotProduct, Pi.single_apply]⟩⟩
    apply csSup_le (Set.range_nonempty (fun y : X => gramDeviation E y.val))
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    let D := offGram (errorVectors E x)
    let a := ‖flatHS D‖
    change gramDeviation E x ≤ b^2
    rw [← norm_offGram]
    change a^2 ≤ b^2
    by_cases hz : a = 0
    · simpa [hz] using sq_nonneg b
    have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let W : Matrix κ κ ℂ := a⁻¹ • D
    have hflat : flatHS W = ((a : ℂ)⁻¹) • flatHS D := by
      ext p
      simp [W, flatHS, Complex.real_smul, smul_eq_mul]
    have hW : admissible W := by
      refine ⟨(offGram_hermitian _).smul (IsSelfAdjoint.all _), ?_, ?_⟩
      · intro i; simp [W, D, offGram]
      · rw [hflat, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        exact inv_mul_cancel₀ hz
    have hq := (unit_opNorm_iff _ (test_hermitian E W hW.1) b hb).1 (hw W hW) x hx
    rw [test_pairing E W hW.2.1 x, hflat] at hq
    change |(inner ℂ ((a:ℂ)⁻¹ • flatHS D) (flatHS D)).re| ≤ b at hq
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K] at hq
    change |(starRingEnd ℂ ((a:ℂ)⁻¹) * (a:ℂ)^2).re| ≤ b at hq
    have hh : starRingEnd ℂ ((a:ℂ)⁻¹) * (a:ℂ)^2 = a := by
      simp [pow_two, ← mul_assoc, hz]
    simp only [hh, Complex.ofReal_re, abs_of_pos ha] at hq
    exact (sq_le_sq₀ ha.le hb).mpr hq

#print axioms defect_dual_bounds

def relativeCompression (E : κ → Matrix (Fin n) (Fin d) ℂ) (W : Matrix κ κ ℂ) : Physical d :=
  ∑ i, ∑ j, W i j • ((E i)ᴴ * E j)

private theorem conjugate_test {W : Matrix κ κ ℂ} (h : admissible W) :
    admissible (W.map (starRingEnd ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [Matrix.map_apply, Complex.star_def] using congrArg (starRingEnd ℂ) (h.1.apply i j)
  · intro i; simp [Matrix.map_apply, h.2.1]
  · have he : ‖flatHS (W.map (starRingEnd ℂ))‖^2 = ‖flatHS W‖^2 := by
      simp [EuclideanSpace.norm_sq_eq, flatHS, Matrix.map_apply]
    have hn : ‖flatHS (W.map (starRingEnd ℂ))‖ = ‖flatHS W‖ :=
      by exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
    exact hn.trans h.2.2

/-- Proposition 1(1), exactly with the coefficients `W i j` used in the
paper. The code-coordinate compression has the same nonzero block as the
physical compression to the code. Zero diagonal restricts the sum to i ≠ j. -/
theorem defect_eq_sup_compression (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) :
    knillLaflammeDefect E =
      sSup (Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} => ‖relativeCompression E W.val‖)) := by
  let S := Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} => ‖relativeCompression E W.val‖)
  have htest (W : Matrix κ κ ℂ) : testOperator E (W.map (starRingEnd ℂ)) = relativeCompression E W := by
    simp [testOperator, relativeCompression, Matrix.map_apply, Complex.star_def]
  have hrel (W : Matrix κ κ ℂ) : relativeCompression E (W.map (starRingEnd ℂ)) = testOperator E W := rfl
  have hC : 0 ≤ knillLaflammeDefect E := Real.sqrt_nonneg _
  have hupper : ∀ y ∈ S, y ≤ knillLaflammeDefect E := by
    rintro _ ⟨w,rfl⟩
    change ‖relativeCompression E w.val‖ ≤ knillLaflammeDefect E
    rw [← htest]
    exact (defect_dual_bounds E hE _ hC).1 le_rfl _ (conjugate_test w.property)
  have hbs : BddAbove S := ⟨_, hupper⟩
  by_cases hh : S.Nonempty
  · have hs : 0 ≤ sSup S := by
      obtain ⟨y,hy⟩ := hh
      obtain ⟨w,rfl⟩ := hy
      exact (norm_nonneg _).trans (le_csSup hbs ⟨w,rfl⟩)
    apply le_antisymm _ (csSup_le hh hupper)
    apply (defect_dual_bounds E hE _ hs).2
    intro W hW
    rw [← hrel]
    exact le_csSup hbs ⟨⟨_, conjugate_test hW⟩,rfl⟩
  · have hempty := Set.not_nonempty_iff_eq_empty.mp hh
    change knillLaflammeDefect E = sSup S
    rw [hempty, Real.sSup_empty]
    apply le_antisymm _ hC
    apply (defect_dual_bounds E hE 0 le_rfl).2
    intro W hW
    exact False.elim (hh ⟨_, ⟨⟨W,hW⟩,rfl⟩⟩)

#print axioms defect_eq_sup_compression

private theorem embedded_norm (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ * J = 1) (A : Physical d) :
    ‖J*A*Jᴴ‖ = ‖A‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hJ, norm_one] at h
  have hn : ‖J‖ = 1 := by nlinarith [norm_nonneg J]
  have hstar : ‖Jᴴ‖ = 1 := (Matrix.l2_opNorm_conjTranspose J).trans hn
  have hback : Jᴴ*(J*A*Jᴴ)*J = A := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, Matrix.mul_one]
  apply le_antisymm
  · calc _ ≤ ‖J*A‖ * ‖Jᴴ‖ := Matrix.l2_opNorm_mul _ _
         _ = ‖J*A‖ := by rw [hstar, mul_one]
         _ ≤ ‖A‖ := by simpa [hn] using Matrix.l2_opNorm_mul J A
  · calc _ = ‖Jᴴ*(J*A*Jᴴ)*J‖ := congrArg _ hback.symm
         _ ≤ ‖Jᴴ*(J*A*Jᴴ)‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
         _ = ‖Jᴴ*(J*A*Jᴴ)‖ := by rw [hn, mul_one]
         _ ≤ ‖J*A*Jᴴ‖ := by simpa [hstar] using Matrix.l2_opNorm_mul Jᴴ (J*A*Jᴴ)

/-- The same supremum, with the two physical code projections written explicitly. -/
theorem defect_eq_physical_sup (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J = 1) :
    let P := J*Jᴴ
    knillLaflammeDefect (fun i => (U i : Physical n)*J) =
      sSup (Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} =>
        ‖P * (∑ i, ∑ j, W.val i j • ((U i : Physical n)ᴴ*(U j : Physical n))) * P‖)) := by
  let E := fun i => (U i : Physical n)*J
  have hE (i) : (E i)ᴴ * E i = 1 := by
    dsimp [E]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]
  rw [defect_eq_sup_compression E hE]
  congr 2
  funext W
  rw [← embedded_norm J hJ]
  congr 1
  simp [relativeCompression, E, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

#print axioms defect_eq_physical_sup
end QECVerification
