import FiveQubit.FinalPurityBarrier
import FiveQubit.FinalFoldBranches

/-!
# Minimum output entropy on the error code

The output of the 150-error channel on the encoded state is the uniform
flagged state of the six reduced outputs, with five identical copies of
each flag. This calculation is independent of the SDP.
-/
noncomputable section
namespace FiveQubit.FinalPurity
open Gates Code Matrix Finset Real
open scoped ComplexOrder

def reorder : Physical ≃ ((Gates.Flag × F) × F) where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, p.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def flaggedCode (ρ : State Site) : State ((Gates.Flag × F) × F) :=
  State.flagged (fun i : Gates.Flag × F => single ρ i.1)

theorem code_output (ρ : State Site) :
    noisy ρ = (flaggedCode ρ).mat.submatrix reorder reorder := by
  ext ⟨t,b,e⟩ ⟨s,c,f⟩
  rw [noisy, code_identity, appendMixed, Matrix.of_apply, ← active_eq, State.flagged_apply]
  change _ = (flaggedCode ρ).mat ((t,e),b) ((s,f),c)
  rw [flaggedCode, State.flagged_apply]
  simp only [Complex.real_smul, Fintype.card_prod, Complex.ofReal_inv, Complex.ofReal_natCast,
    ZMod.card, Prod.mk.injEq]
  split_ifs <;> simp_all
  ring

def restrictedCode (ρ : State Site) : State Physical where
  mat := noisy ρ
  psd := by
    rw [code_output]
    exact (flaggedCode ρ).psd.submatrix reorder
  tr_one := by
    rw [code_output]
    exact (Equiv.sum_comp reorder (fun j => (flaggedCode ρ).mat j j)).trans (flaggedCode ρ).tr_one

theorem restricted_entropy (ρ : State Site) :
    (restrictedCode ρ).entropy = log 30 + avgS (single ρ) := by
  rw [Fold.entropy_reorder reorder _ _ (code_output ρ), flaggedCode, State.entropy_flagged]
  simp only [Fintype.card_prod, ZMod.card, Fintype.sum_prod_type, sum_const, card_univ,
    nsmul_eq_mul, avgS, mean, ← Finset.mul_sum]
  norm_num
  ring

theorem restricted_minimum : minOutput restrictedCode = log 150 - log 5 + s₁ := by
  rw [← log_div (by norm_num) (by norm_num), show (150:ℝ)/5 = 30 by norm_num]
  apply shifted_inf (State.mixed _) id Function.surjective_id _ (fun ρ => avgS (single ρ))
    (fun _ => avgS_nonnegative _) (log 30)
  exact restricted_entropy

theorem restricted_purity_equivalence :
    log 150 - log (1 + defectSq / 150) ≤ minOutput restrictedCode ↔ -log pMax ≤ s₁ := by
  rw [restricted_minimum, code_bound_equivalence]

/-- The full test replaces a failed projection by the maximally mixed state. -/
def decoder (ρ : State Physical) : State Site where
  mat := Code.decode ρ.mat
  psd := by
    let B : Block := 1 - codeProjection
    have hB : Bᴴ * B = B := by
      dsimp [B]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, codeProjection_hermitian,
        Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        codeProjection_idempotent, sub_self, sub_zero]
    have ht := (ρ.psd.mul_mul_conjTranspose_same B).trace_nonneg
    rw [Matrix.trace_mul_cycle, hB] at ht
    have hp : (0:ℂ) ≤ (25:ℂ)⁻¹ := by
      simp
    rw [Code.decode, div_eq_mul_inv]
    exact (ρ.psd.conjTranspose_mul_mul_same L).add (PosSemidef.one.smul (mul_nonneg ht hp))
  tr_one := by
    have size : (Fintype.card Site : ℂ) = 25 := by
      norm_num [Site, Fintype.card_prod, ZMod.card]
    rw [Code.decode, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      size, div_mul_cancel₀ _ (by norm_num), Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_mul_cycle]
    unfold codeProjection
    rw [add_sub_cancel, ρ.tr_one]

theorem decoder_onto : Function.Surjective decoder := by
  intro ρ
  exact ⟨ρ.encode L L_isometry, State.ext (Code.decode_encode ρ.mat)⟩

def fullCode (ρ : State Physical) : State Physical := restrictedCode (decoder ρ)

theorem fullCode_matrix (ρ : State Physical) : (fullCode ρ).mat = Code.test ρ.mat := by
  change noise (L * Code.decode ρ.mat * Lᴴ) = _
  rw [Code.code_identity, Code.full_test]

theorem full_minimum : minOutput fullCode = log 150 - log 5 + s₁ := by
  rw [← log_div (by norm_num) (by norm_num), show (150:ℝ)/5 = 30 by norm_num]
  apply shifted_inf (State.mixed _) decoder decoder_onto _ (fun ρ => avgS (single ρ))
    (fun _ => avgS_nonnegative _) (log 30)
  intro ρ
  exact restricted_entropy (decoder ρ)

theorem full_purity_equivalence :
    log 150 - log (1 + defectSq / 150) ≤ minOutput fullCode ↔ -log pMax ≤ s₁ := by
  rw [full_minimum, code_bound_equivalence]

#print axioms fullCode_matrix
#print axioms full_minimum
#print axioms full_purity_equivalence
#print axioms restricted_minimum
#print axioms restricted_purity_equivalence

def active (ρ : State Site) := State.flagged (single ρ)

theorem restricted_matrix (ρ : State Site) : (restrictedCode ρ).mat =
    appendMixed (active ρ).mat := by
  change noise (L * ρ.mat * Lᴴ) = appendMixed (State.flagged (single ρ)).mat
  rw [Code.code_identity, active_eq]

private def swapOut : Physical ≃ (F × Output) where
  toFun p := (p.2.2,p.1,p.2.1)
  invFun p := (p.2.1,p.2.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem append_entropy (σ : State Physical) (ρ : State Output)
    (h : σ.mat = appendMixed ρ.mat) : σ.entropy = log 5 + ρ.entropy := by
  let s : F → State Output := fun _ => ρ
  have he : σ.mat = (State.flagged s).mat.submatrix swapOut swapOut := by
    rw [h]
    ext ⟨t,b,e⟩ ⟨u,c,f⟩
    change (if e=f then (5:ℂ)⁻¹ * ρ.mat (t,b) (u,c) else 0) =
      (State.flagged s).mat (e,t,b) (f,u,c)
    rw [State.flagged_apply]
    simp [s, ZMod.card, Complex.real_smul]
  rw [Fold.entropy_reorder swapOut _ _ he, State.entropy_flagged]
  norm_num [s, ZMod.card, nsmul_eq_mul]
  ring

theorem average_restricted (E : Ensemble (State Site)) :
    (average restrictedCode E).mat = appendMixed (average active E).mat := by
  ext ⟨t,b,e⟩ ⟨u,c,f⟩
  simp only [average, State.blend, Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply,
    restricted_matrix, appendMixed, Matrix.of_apply, Complex.real_smul]
  by_cases h : e=f
  · simp only [h, ite_true, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  · simp [h]

theorem information_restricted (E : Ensemble (State Site)) :
    info restrictedCode E = info active E := by
  have h (ρ : State Site) : (restrictedCode ρ).entropy = log 5 + (active ρ).entropy :=
    append_entropy _ _ (restricted_matrix ρ)
  simp only [info, append_entropy _ _ (average_restricted E), h, mul_add, sum_add_distrib,
    ← sum_mul, E.normalized, one_mul]
  ring

theorem restricted_chi : chi restrictedCode = chi active := by
  unfold chi
  rw [funext information_restricted]

theorem full_chi : chi fullCode = chi active :=
  (Fold.chi_surj restrictedCode decoder decoder_onto).trans restricted_chi

theorem full_chi_value : chi fullCode = (log 5 - s₁) / log 2 := by
  rw [full_chi, ← Fold.chi_surj active restrict32 restrict32_onto]
  exact chi_eq_one

#print axioms full_chi
#print axioms full_chi_value
end FiveQubit.FinalPurity
