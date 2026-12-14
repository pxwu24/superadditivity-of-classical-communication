import WordRates
import Mathlib.Logic.Equiv.Fin.Basic

/-! Reindexing the one- and two-use word channels gives exactly the
literal one- and two-use Kraus maps used in the entropy comparisons. -/
namespace QECShor.WordKraus
open BlockEnsembles Matrix Finset Filter
open scoped Topology Matrix Kronecker ComplexOrder
noncomputable section

theorem chi_input_equiv {X Y Z : Type} (e : X ≃ Y) (E : Z → ℝ) (mix : Mix Z) (f : Y → Z) :
    chi E (@mix) (f ∘ e) = chi E (@mix) f := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.label,a.finite,a.w,e ∘ a.states⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨a.label,a.finite,a.w,e.symm ∘ a.states⟩,?_⟩
    simp [information,Function.comp_def]

def densityEquiv {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    Density A ≃ Density B where
  toFun := pull e.symm
  invFun := pull e
  left_inv x := by apply Subtype.ext; ext i j; simp [pull]
  right_inv x := by apply Subtype.ext; ext i j; simp [pull]

variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]
  (V : K → Matrix O I ℂ)
def firstBasis (X : Type) : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
def twoBasis (X : Type) : (Fin 2 → X) ≃ X×X := finTwoArrowEquiv X

theorem one_word_action (X : Matrix (Fin 1 → I) (Fin 1 → I) ℂ) :
    (action V 1 X).submatrix (firstBasis O).symm (firstBasis O).symm =
      ∑ k, V k * X.submatrix (firstBasis I).symm (firstBasis I).symm * (V k)ᴴ := by
  have hv (k : K) : (op V 1 ((firstBasis K).symm k)).submatrix (firstBasis O).symm (firstBasis I).symm = V k := by
    ext i j
    simp [op,firstBasis,Equiv.funUnique]
  have h (k : K) :
      (op V 1 ((firstBasis K).symm k) * X * (op V 1 ((firstBasis K).symm k))ᴴ).submatrix
        (firstBasis O).symm (firstBasis O).symm = V k * X.submatrix (firstBasis I).symm (firstBasis I).symm * (V k)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (firstBasis I).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (firstBasis I).symm _,← Matrix.conjTranspose_submatrix,hv]
  ext i j
  simp only [action,Matrix.submatrix_apply,Matrix.sum_apply]
  rw [← Equiv.sum_comp (firstBasis K).symm (fun k => (op V 1 k * X * (op V 1 k)ᴴ)
    ((firstBasis O).symm i) ((firstBasis O).symm j))]
  exact sum_congr rfl fun k _ => congrArg (fun M : Matrix O O ℂ => M i j) (h k)

theorem two_word_action (X : Matrix (Fin 2 → I) (Fin 2 → I) ℂ) :
    (action V 2 X).submatrix (twoBasis O).symm (twoBasis O).symm =
      ∑ k, ∑ l, (V k ⊗ₖ V l) * X.submatrix (twoBasis I).symm (twoBasis I).symm * (V k ⊗ₖ V l)ᴴ := by
  have hv (k l : K) : (op V 2 ((twoBasis K).symm (k,l))).submatrix
      (twoBasis O).symm (twoBasis I).symm = V k ⊗ₖ V l := by
    ext ⟨a,b⟩ ⟨i,j⟩
    simp [op,twoBasis,finTwoArrowEquiv,Fin.prod_univ_two,Matrix.kroneckerMap_apply]
  have h (k l : K) :
      (op V 2 ((twoBasis K).symm (k,l)) * X * (op V 2 ((twoBasis K).symm (k,l)))ᴴ).submatrix
        (twoBasis O).symm (twoBasis O).symm =
      (V k ⊗ₖ V l) * X.submatrix (twoBasis I).symm (twoBasis I).symm * (V k ⊗ₖ V l)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (twoBasis I).symm _,
      ← Matrix.submatrix_mul_equiv _ _ _ (twoBasis I).symm _,← Matrix.conjTranspose_submatrix,hv]
  ext i j
  simp only [action,Matrix.submatrix_apply,Matrix.sum_apply]
  rw [← Equiv.sum_comp (twoBasis K).symm (fun k => (op V 2 k * X * (op V 2 k)ᴴ)
    ((twoBasis O).symm i) ((twoBasis O).symm j)),Fintype.sum_prod_type]
  apply sum_congr rfl; intro k _
  exact sum_congr rfl fun l _ => congrArg (fun M : Matrix (O×O) (O×O) ℂ => M i j) (h k l)

#print axioms one_word_action
#print axioms two_word_action
end
end QECShor.WordKraus
