import FiveQubit.FinalPurityBarrier
import FiveQubit.Tensor

/-!
# Error Gram matrix and its moments

The column indexed by an error is its image of the encoded input, scaled
by 1/√150. The moment identity holds for every positive integer power.
-/
noncomputable section
namespace FiveQubit.FinalPurity
open Gates Code Matrix Finset ZMod
open scoped ComplexOrder

def image (x : Input) (i : Errors) : Physical → ℂ :=
  errorGate i.2.1 i.1 i.2.2 *ᵥ (L *ᵥ x.val)

theorem image_projector (x : Input) (i : Errors) :
    imageMatrix i (state x) = Dual.projector (image x i) := by
  simp only [imageMatrix, state, vectorState, Tensor.project_push, image]

def columns (x : Input) : Matrix Physical Errors ℂ := Matrix.of fun a i =>
  scale 150 * image x i a

def gram (x : Input) : Matrix Errors Errors ℂ := (columns x)ᴴ * columns x

theorem output_eq (x : Input) : columns x * (columns x)ᴴ = noisy (state x) := by
  have he : noisy (state x) = (150 : ℂ)⁻¹ • ∑ i : Errors, imageMatrix i (state x) := by
    simp only [noisy, noise, Fintype.sum_prod_type, imageMatrix]
  rw [he]
  apply Matrix.ext
  intro a b
  simp only [Matrix.mul_apply, columns, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.sum_apply, image_projector, Dual.projector,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← show star (scale 150) * scale 150 = (150:ℂ)⁻¹ by simpa using scale_sq 150]
  ring

private theorem charpoly_rect {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (B : Matrix I J ℂ) (hc : Fintype.card I = Fintype.card J) :
    (Bᴴ * B).charpoly = (B * Bᴴ).charpoly := by
  have h := Matrix.charpoly_mul_comm' Bᴴ B
  rw [hc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h

theorem gram_charpoly (x : Input) : (gram x).charpoly = (noisy (state x)).charpoly := by
  have hc : Fintype.card Physical = Fintype.card Errors := by
    norm_num [Physical, Errors, Site, Fintype.card_prod, ZMod.card]
  exact (charpoly_rect (columns x) hc).trans (congrArg Matrix.charpoly (output_eq x))

theorem gram_trace (x : Input) (k : ℕ) :
    (gram x ^ (k+1)).trace = (noisy (state x) ^ (k+1)).trace := by
  rw [← output_eq, gram]
  have h (j : ℕ) : columns x * ((columns x)ᴴ * columns x)^j =
      (columns x * (columns x)ᴴ)^j * columns x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih]; simp only [Matrix.mul_assoc]
  rw [pow_succ, pow_succ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    h, Matrix.mul_assoc]

private theorem noisy_entry (ρ : State Site) (t s : Flag) (b c e f : F) :
    noisy ρ (t,b,e) (s,c,f) =
      if t=s ∧ e=f then (30 : ℂ)⁻¹ * (single ρ t).mat b c else 0 := by
  rw [noisy, code_identity, appendMixed, Matrix.of_apply, ← active_eq, State.flagged_apply]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ZMod.card]
  split_ifs <;> simp_all
  ring

theorem noisy_power (ρ : State Site) (k : ℕ) (t : Flag) (b c e : F) :
    (noisy ρ ^ k) (t,b,e) (t,c,e) =
      ((30:ℂ)⁻¹)^k * ((single ρ t).mat ^ k) b c := by
  induction k generalizing b with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single t]
    · rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
      apply sum_congr rfl
      intro d _
      rw [sum_eq_single e]
      · rw [noisy_entry, ite_eq_left ⟨rfl,rfl⟩, ih]
        ring
      · intro f _ hf
        simp [noisy_entry, Ne.symm hf]
      · simp
    · intro s _ hs
      simp [Fintype.sum_prod_type, noisy_entry, Ne.symm hs]
    · simp

theorem gram_moments (x : Input) (k : ℕ) :
    30^k * (gram x ^ (k+1)).trace =
      (6:ℂ)⁻¹ * ∑ t : Flag, ((single (state x) t).mat ^ (k+1)).trace := by
  rw [gram_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, noisy_power,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [pow_succ, inv_pow]
  field_simp
  ring

theorem overlap_norm (x : Input) (i j : Errors) :
    (imageMatrix i (state x) * imageMatrix j (state x)).trace =
      (↑(‖star (image x i) ⬝ᵥ image x j‖^2) : ℂ) := by
  rw [image_projector, image_projector, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Dual.projector,
    Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, map_sum, map_mul,
    Complex.star_def, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem defect_overlaps :
    defectSq = ⨆ x : Input, ∑ i : Errors, ∑ j : Errors,
      if i = j then 0 else ‖star (image x i) ⬝ᵥ image x j‖ ^ 2 := by
  unfold defectSq
  apply congrArg iSup
  funext x
  simp only [offDiagonal, overlap_norm, Complex.re_sum, apply_ite Complex.re,
    Complex.zero_re, Complex.ofReal_re]

#print axioms gram_moments
#print axioms defect_overlaps
end FiveQubit.FinalPurity
