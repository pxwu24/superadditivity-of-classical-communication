import FiveQubit.FinalPurityCode

/-! Kraus representation of the code-test decoder. The failure branch is
a rank-one replacement by each of the 25 basis states with equal weight. -/

noncomputable section
namespace FiveQubit.FinalPurity
open Gates Code Matrix Finset

def reject : Block := 1 - codeProjection

theorem reject_adjoint : rejectᴴ = reject := by
  rw [reject, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, codeProjection_hermitian]

theorem reject_sq : reject * reject = reject := by
  rw [reject, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    codeProjection_idempotent, sub_self, sub_zero]

def decoderK : Option (Site × Physical) → Matrix Site Physical ℂ
  | none => Lᴴ
  | some (a,k) => Matrix.single a k (1/5 : ℂ) * reject

theorem decoderK_complete : ∑ i, (decoderK i)ᴴ * decoderK i = 1 := by
  have elem (a : Site) (k : Physical) : (decoderK (some (a,k)))ᴴ * decoderK (some (a,k)) =
      ((25:ℂ)⁻¹) • (reject * Matrix.single k k 1 * reject) := by
    simp only [decoderK, Matrix.conjTranspose_mul, Matrix.conjTranspose_single,
      reject_adjoint, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc reject, Matrix.single_mul_single_same,
      ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single]
    norm_num
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [elem, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    Matrix.sum_single_one, Matrix.mul_one, reject_sq, sum_const, card_univ,
    Fintype.card_prod, ZMod.card]
  have h : (25:ℂ)⁻¹ • ((25:ℕ) • reject) = reject := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  simp only [decoderK, Matrix.conjTranspose_conjTranspose]
  change L * Lᴴ + (25:ℂ)⁻¹ • ((25:ℕ) • reject) = 1
  rw [h, reject, codeProjection, add_sub_cancel]

theorem decoderK_apply (ρ : Block) :
    ∑ i, decoderK i * ρ * (decoderK i)ᴴ = Code.decode ρ := by
  have elem (a : Site) (k : Physical) :
      decoderK (some (a,k)) * ρ * (decoderK (some (a,k)))ᴴ =
      ((reject * ρ * reject) k k / 25) • Matrix.single a a (1:ℂ) := by
    simp only [decoderK, Matrix.conjTranspose_mul, Matrix.conjTranspose_single,
      reject_adjoint, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [Matrix.mul_assoc (Matrix.single a k (1/5 : ℂ)), ← Matrix.mul_assoc,
      Matrix.mul_assoc (Matrix.single a k (1/5 : ℂ)), Matrix.single_mul_mul_single]
    norm_num
    congr 1
    ring
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [elem, ← Finset.sum_smul, ← Finset.sum_div, ← Finset.smul_sum,
    Matrix.sum_single_one]
  have ht : (∑ k, (reject * ρ * reject) k k) = (reject * ρ).trace := by
    change (reject * ρ * reject).trace = _
    rw [Matrix.trace_mul_cycle, reject_sq]
  rw [ht]
  simp only [decoderK, Matrix.conjTranspose_conjTranspose, Code.decode, reject]

theorem decoderK_onto (n : ℕ) : Function.Surjective (Fold.uses n decoderK decoderK_complete) := by
  apply Fold.uses_onto n decoderK decoderK_complete L_isometry none
  intro i
  have h : reject * L = 0 := by
    rw [reject, Matrix.sub_mul, Matrix.one_mul, code_accept, sub_self]
  cases i with
  | none => simp [decoderK, L_isometry]
  | some p => simp [decoderK, Matrix.mul_assoc, h]

#print axioms decoderK_apply
#print axioms decoderK_onto

/-!
# Arbitrarily many code tests

Use the decoded representation of the test. The decoder and active channel
act by tensor products of Kraus families. The extra maximally mixed outputs
are grouped into one register indexed by strings of length n.
-/
open Real
open scoped ComplexOrder

theorem test_factorization (X : Block) :
    Code.test X = appendMixed (activeChannel (∑ i, decoderK i * X * (decoderK i)ᴴ)) := by
  rw [decoderK_apply, Code.full_test]

variable {X I : Type} [Fintype I] [DecidableEq I]

def appendN (n : ℕ) (N : X → State I) (x : X) :=
  State.flagged (fun _ : Fin n → F => N x)

theorem appendN_entropy (n : ℕ) (N : X → State I) (x : X) :
    (appendN n N x).entropy = n * log 5 + (N x).entropy := by
  rw [appendN, State.entropy_flagged]
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem appendN_average (n : ℕ) (N : X → State I) (E : Ensemble X) :
    average (appendN n N) E = State.flagged (fun _ : Fin n → F => average N E) := by
  exact State.blend_flagged E.p E.nonneg E.normalized (fun j _ => N (E.msg j))

theorem appendN_info (n : ℕ) (N : X → State I) (E : Ensemble X) :
    info (appendN n N) E = info N E := by
  have h : (average (appendN n N) E).entropy = n * log 5 + (average N E).entropy := by
    rw [appendN_average]
    exact appendN_entropy n (fun _ : Unit => average N E) ()
  simp only [info, h, appendN_entropy, mul_add, sum_add_distrib, ← sum_mul,
    E.normalized, one_mul]
  ring

theorem appendN_chi (n : ℕ) (N : X → State I) : chi (appendN n N) = chi N := by
  unfold chi
  rw [funext (appendN_info n N)]

theorem appendN_min (n : ℕ) (N : X → State I) (x : X) :
    minOutput (appendN n N) = n * log 5 + minOutput N := by
  apply shifted_inf x id Function.surjective_id _ (fun y => (N y).entropy)
    (fun _ => State.entropy_nonneg _) (n * log 5)
  exact appendN_entropy n N

def restrictedN (n : ℕ) := appendN n (Fold.uses n K kraus_complete)
def fullN (n : ℕ) := restrictedN n ∘ Fold.uses n decoderK decoderK_complete

theorem fullN_range (n : ℕ) : Set.range (fullN n) = Set.range (restrictedN n) :=
  Fold.range_surj _ _ (decoderK_onto n)

theorem fullN_minimum (n : ℕ) :
    minOutput (fullN n) = minOutput (Fold.uses n K kraus_complete) + n * log 5 := by
  rw [fullN, Fold.min_surj _ _ (decoderK_onto n), restrictedN,
    appendN_min _ _ (State.mixed _), add_comm]

theorem fullN_chi (n : ℕ) : chi (fullN n) = chi (Fold.uses n K kraus_complete) := by
  rw [fullN, Fold.chi_surj _ _ (decoderK_onto n), restrictedN, appendN_chi]

#print axioms test_factorization
#print axioms fullN_minimum
#print axioms fullN_chi
end FiveQubit.FinalPurity
