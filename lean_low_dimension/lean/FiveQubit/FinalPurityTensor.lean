import FiveQubit.FinalPurityDecoder

/-!
# Matrix-unit check of the tensor product of code tests

After the fixed register permutation `group`, the decoded N-use channel on
an arbitrary density operator agrees with the linear extension of the N-fold
product of the original test on matrix units.
-/
noncomputable section
namespace FiveQubit.FinalPurity
open Gates Code Matrix Finset
open Fold (tp nthK)
open scoped ComplexOrder

variable {X Y I : Type} [Fintype X] [Fintype I] {n : ℕ}

def act (T : I → Matrix Y X ℂ) (A : Matrix X X ℂ) :=
  ∑ i, T i * A * (T i)ᴴ

theorem act_sum {J : Type} [Fintype J] (T : I → Matrix Y X ℂ)
    (A : J → Matrix X X ℂ) : act T (∑ j, A j) = ∑ j, act T (A j) := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_comm

theorem act_smul (T : I → Matrix Y X ℂ) (A : Matrix X X ℂ) (c : ℂ) :
    act T (c • A) = c • act T A := by
  simp only [act, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem act_product (T : I → Matrix Y X ℂ) (A : Fin n → Matrix X X ℂ) :
    act (nthK n T) (tp A) = tp (fun i => act T (A i)) := by
  simp only [act, nthK, Fold.tp_adj, Fold.tp_mul]
  ext x y
  simp only [Matrix.sum_apply, tp, Matrix.of_apply]
  exact (Fintype.prod_sum
    (fun i : Fin n => fun j : I => (T j * A i * (T j)ᴴ) (x i) (y i))).symm

omit [Fintype X] in
theorem basis_unit [DecidableEq X] (a b : Fin n → X) :
    Matrix.single a b (1:ℂ) = tp (fun i => Matrix.single (a i) (b i) (1:ℂ)) := by
  ext x y
  by_cases h : a=x ∧ b=y
  · rcases h with ⟨rfl,rfl⟩
    simp [tp]
  rw [Matrix.single_apply_of_ne a b (1 : ℂ) x y h]
  symm
  simp only [tp, Matrix.of_apply]
  by_cases h1 : a=x
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show b ≠ y from fun h2 => h ⟨h1,h2⟩)
    exact prod_eq_zero (mem_univ i) (Matrix.single_apply_of_col_ne _ _ hi _)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h1
    exact prod_eq_zero (mem_univ i) (Matrix.single_apply_of_row_ne hi _ _ _)

abbrev Space (n : ℕ) := Fin n → Physical

def group (n : ℕ) : Space n ≃ ((Fin n → F) × (Fin n → Output)) where
  toFun x := (fun i => (x i).2.2, fun i => ((x i).1, (x i).2.1))
  invFun p := fun i => ((p.2 i).1, (p.2 i).2, p.1 i)
  left_inv _ := rfl
  right_inv _ := rfl

def liftOutput (A : Matrix (Fin n → Output) (Fin n → Output) ℂ) :
    Matrix (Space n) (Space n) ℂ := Matrix.of fun x y =>
  if (group n x).1 = (group n y).1 then
    ((5:ℂ)⁻¹)^n * A (group n x).2 (group n y).2 else 0

theorem lift_product (A : Fin n → Matrix Output Output ℂ) :
    liftOutput (tp A) = tp (fun i => appendMixed (A i)) := by
  ext x y
  simp only [liftOutput, Matrix.of_apply, tp, appendMixed]
  by_cases h : (group n x).1 = (group n y).1
  · rw [ite_eq_left h]
    have he (i : Fin n) : (x i).2.2 = (y i).2.2 := congrFun h i
    simp only [he, ite_true, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem lift_sum {J : Type} [Fintype J]
    (A : J → Matrix (Fin n → Output) (Fin n → Output) ℂ) :
    liftOutput (∑ j, A j) = ∑ j, liftOutput (A j) := by
  ext x y
  by_cases h : (group n x).1 = (group n y).1 <;>
    simp [Matrix.sum_apply, liftOutput, h, Finset.mul_sum]

theorem lift_smul (A : Matrix (Fin n → Output) (Fin n → Output) ℂ) (c : ℂ) :
    liftOutput (c • A) = c • liftOutput A := by
  ext x y
  by_cases h : (group n x).1 = (group n y).1 <;>
    simp [liftOutput, h, mul_left_comm]

def testTensor (X : Matrix (Space n) (Space n) ℂ) :=
  ∑ a, ∑ b, X a b • tp (fun i => Code.test (Matrix.single (a i) (b i) 1))

theorem tensor_identity (X : Matrix (Space n) (Space n) ℂ) :
    liftOutput (act (nthK n K) (act (nthK n decoderK) X)) = testTensor X := by
  have decomp : X = ∑ a, ∑ b, X a b • Matrix.single a b (1:ℂ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single X
  conv_lhs => rw [decomp]
  simp only [act_sum, act_smul, lift_sum, lift_smul, basis_unit, act_product, lift_product]
  unfold testTensor
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [test_factorization, activeChannel, act]

theorem fullN_tensor (ρ : State (Space n)) :
    (fullN n ρ).mat.submatrix (group n) (group n) = testTensor ρ.mat := by
  rw [← tensor_identity]
  ext x y
  change (State.flagged (fun _ : Fin n → F =>
    (Fold.uses n K kraus_complete) (Fold.uses n decoderK decoderK_complete ρ))).mat
      ((group n x).1,(group n x).2) ((group n y).1,(group n y).2) = _
  rw [State.flagged_apply]
  simp only [liftOutput, Matrix.of_apply, Complex.real_smul, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat, inv_pow]
  rfl

/-- The tensor power in the original physical ordering. -/
def testN (n : ℕ) (ρ : State (Space n)) : State (Space n) where
  mat := testTensor ρ.mat
  psd := by
    rw [← fullN_tensor]
    exact (fullN n ρ).psd.submatrix (group n)
  tr_one := by
    rw [← fullN_tensor]
    exact (Equiv.sum_comp (group n) (fun j => (fullN n ρ).mat j j)).trans (fullN n ρ).tr_one

theorem testN_entropy (ρ : State (Space n)) :
    (testN n ρ).entropy = (fullN n ρ).entropy :=
  Fold.entropy_reorder (group n) _ _ (fullN_tensor ρ).symm

theorem testN_minimum (n : ℕ) :
    minOutput (testN n) = minOutput (Fold.uses n K kraus_complete) + n * Real.log 5 := by
  rw [← fullN_minimum]
  simp only [minOutput, testN_entropy]

theorem testN_info (E : Ensemble (State (Space n))) : info (testN n) E = info (fullN n) E := by
  have h : (average (testN n) E).entropy = (average (fullN n) E).entropy := by
    apply Fold.entropy_reorder (group n)
    ext x y
    simp only [average, State.blend, Function.comp_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.submatrix_apply]
    refine sum_congr rfl fun j _ => ?_
    exact congrArg (E.p j • ·) (congrArg (fun M => M x y) (fullN_tensor (E.msg j)).symm)
  simp only [info, h, testN_entropy]

theorem testN_chi (n : ℕ) : chi (testN n) = chi (Fold.uses n K kraus_complete) := by
  rw [← fullN_chi]
  unfold chi
  rw [funext testN_info]

#print axioms fullN_tensor
#print axioms testN_minimum
#print axioms testN_chi
end FiveQubit.FinalPurity
