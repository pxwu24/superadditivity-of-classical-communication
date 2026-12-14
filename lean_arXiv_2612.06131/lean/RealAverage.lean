import RealCompression
import RealNorm
import SingleDual

/-! The operator norm reduction for the controlled errors of the finite construction. -/
open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal
variable {κ I : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
  [Fintype I] [Nonempty I] [DecidableEq I]

def weighted {γ : Type*} (A : κ → κ → Matrix γ γ ℂ) (W : Matrix κ κ ℂ) :=
  ∑ i, ∑ j, W i j • A i j

private theorem conj_weighted (A : κ → κ → Matrix I I ℂ) (W : Matrix κ κ ℂ) :
    (weighted A (W.map (starRingEnd ℂ))).map (starRingEnd ℂ) =
      weighted (fun i j => (A i j).map (starRingEnd ℂ)) W := by
  ext a b
  simp [weighted, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]

theorem weighted_pair (A : κ → κ → Matrix I I ℂ) (W : Matrix κ κ ℂ) :
    weighted (fun i j => realify (A i j)) W =
      changeBasis I * blockPair (weighted A W) ((weighted A (W.map (starRingEnd ℂ))).map (starRingEnd ℂ)) *
        (changeBasis I)ᴴ := by
  rw [conj_weighted]
  have hblock : weighted (fun i j => blockPair (A i j) ((A i j).map (starRingEnd ℂ))) W =
      blockPair (weighted A W) (weighted (fun i j => (A i j).map (starRingEnd ℂ)) W) := by
    ext (a|a) (b|b) <;>
      simp [weighted, blockPair, Matrix.fromBlocks, Matrix.sum_apply, Matrix.smul_apply]
  rw [← hblock]
  simp only [weighted, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← realify_conjugation]

theorem weighted_norm (A : κ → κ → Matrix I I ℂ) (W : Matrix κ κ ℂ) :
    ‖weighted (fun i j => realify (A i j)) W‖ =
      max ‖weighted A W‖ ‖weighted A (W.map (starRingEnd ℂ))‖ := by
  let K := changeBasis I
  have hK : Kᴴ * K = 1 := changeBasis_star_mul
  have hKn : ‖K‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self K
    rw [hK, norm_one] at h
    nlinarith [norm_nonneg K]
  have hKn' : ‖Kᴴ‖ = 1 := (Matrix.l2_opNorm_conjTranspose K).trans hKn
  have he (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) : ‖K*X*Kᴴ‖ = ‖X‖ := by
    have h₁ (Y : Matrix (I ⊕ I) (I ⊕ I) ℂ) : ‖K*Y*Kᴴ‖ ≤ ‖Y‖ := by
      calc _ ≤ ‖K*Y‖ * ‖Kᴴ‖ := Matrix.l2_opNorm_mul _ _
           _ = ‖K*Y‖ := by rw [hKn', mul_one]
           _ ≤ _ := by simpa [hKn] using Matrix.l2_opNorm_mul K Y
    apply le_antisymm (h₁ X)
    have hh : Kᴴ*(K*X*Kᴴ)*K = X := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K, hK, Matrix.one_mul, Matrix.mul_one]
    calc _ = ‖Kᴴ*(K*X*Kᴴ)*K‖ := congrArg _ hh.symm
         _ ≤ ‖Kᴴ*(K*X*Kᴴ)‖*‖K‖ := Matrix.l2_opNorm_mul _ _
         _ = ‖Kᴴ*(K*X*Kᴴ)‖ := by rw [hKn, mul_one]
         _ ≤ _ := by simpa [hKn'] using Matrix.l2_opNorm_mul Kᴴ (K*X*Kᴴ)
  rw [weighted_pair, he, blockPair, block_pair_norm, conjugate_norm]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
open QECVerification

/-- Transport to the finite coordinate labels used in the channel of Theorem 1. -/
def finiteError (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ) :=
  (decodedError Q ref i).submatrix (Fintype.equivFin (α × (I ⊕ I))).symm (Fintype.equivFin (I ⊕ I)).symm

private theorem finite_gram (Q : α → κ → unitary (Matrix I I ℂ)) (ref i j : κ) :
    (finiteError Q ref i)ᴴ * finiteError Q ref j =
      (realify (relativeAverage Q i j)).submatrix (Fintype.equivFin (I ⊕ I)).symm
        (Fintype.equivFin (I ⊕ I)).symm := by
  simp [finiteError, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, decoded_compression]

/-- Lemma 1 of the supplement in decoded coordinates. The label `ref` is the
first error. The finite control register specializes to the 32 control strings. -/
theorem defect_of_relative_average (Q : α → κ → unitary (Matrix I I ℂ)) (ref : κ) :
    knillLaflammeDefect (finiteError Q ref) =
      sSup (Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} => ‖weighted (relativeAverage Q) W.val‖)) := by
  classical
  have hE (i) : (finiteError Q ref i)ᴴ * finiteError Q ref i = 1 := by
    rw [finite_gram, relativeAverage_diag, realify_one, Matrix.submatrix_one_equiv]
  let X := {W : Matrix κ κ ℂ // admissible W}
  let f : X → ℝ := fun w => ‖weighted (relativeAverage Q) w.val‖
  let h : X → ℝ := fun w => ‖relativeCompression (finiteError Q ref) w.val‖
  have conjW {W : Matrix κ κ ℂ} (hw : admissible W) : admissible (W.map (starRingEnd ℂ)) := by
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      simpa [Matrix.map_apply, Complex.star_def] using congrArg (starRingEnd ℂ) (hw.1.apply i j)
    · intro i; simp [Matrix.map_apply, hw.2.1]
    · have he : ‖flatHS (W.map (starRingEnd ℂ))‖^2 = ‖flatHS W‖^2 := by
        simp [EuclideanSpace.norm_sq_eq, flatHS, Matrix.map_apply]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans hw.2.2
  let g : X → X := fun w => ⟨w.val.map (starRingEnd ℂ), conjW w.property⟩
  have hval (w : X) : h w = max (f w) (f (g w)) := by
    have he : relativeCompression (finiteError Q ref) w.val =
        (weighted (fun i j => realify (relativeAverage Q i j)) w.val).submatrix
          (Fintype.equivFin (I ⊕ I)).symm (Fintype.equivFin (I ⊕ I)).symm := by
      ext i j
      simp [relativeCompression, weighted, finite_gram, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    change ‖relativeCompression (finiteError Q ref) w.val‖ = _
    rw [he, relabel_norm, weighted_norm]
  have hbd : BddAbove (Set.range h) := by
    refine ⟨knillLaflammeDefect (finiteError Q ref), ?_⟩
    rintro _ ⟨w,rfl⟩
    have hcc : 0 ≤ knillLaflammeDefect (finiteError Q ref) := Real.sqrt_nonneg _
    have ht := (defect_dual_bounds _ hE _ hcc).1 le_rfl _ (conjW w.property)
    simpa [testOperator, h, relativeCompression, Matrix.map_apply, Complex.star_def] using ht
  rw [defect_eq_sup_compression _ hE]
  change sSup (Set.range h) = sSup (Set.range f)
  cases isEmpty_or_nonempty X with
  | inl hx => simp [Set.range_eq_empty]
  | inr hx =>
    have hu (w : X) : f w ≤ h w := (le_max_left _ _).trans_eq (hval w).symm
    have hb : BddAbove (Set.range f) := by
      obtain ⟨b,hb⟩ := hbd
      exact ⟨b, fun _ ⟨w,hw⟩ => hw ▸ (hu w).trans (hb ⟨w,rfl⟩)⟩
    apply le_antisymm (csSup_le (Set.range_nonempty h) ?_) (csSup_le (Set.range_nonempty f) ?_)
    · rintro _ ⟨w,rfl⟩
      rw [hval]
      exact max_le (le_csSup hb ⟨w,rfl⟩) (le_csSup hb ⟨g w,rfl⟩)
    · rintro _ ⟨w,rfl⟩
      exact (hu w).trans (le_csSup hbd ⟨w,rfl⟩)

#print axioms defect_of_relative_average
end QECReal
