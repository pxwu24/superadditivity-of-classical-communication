import FlagTensor
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Matrix entries and normalization of the Kraus operators for arbitrary
numbers of independent channel uses. -/
namespace QECShor.WordKraus
open Matrix Finset
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I]

def op (V : K → Matrix O I ℂ) (n : ℕ) (s : Fin n → K) :
    Matrix (Fin n → O) (Fin n → I) ℂ := fun o i => ∏ t, V (s t) (o t) (i t)

private theorem sum_prod {n : ℕ} {B : Type} [Fintype B] (f : Fin n → B → ℂ) :
    (∑ x : Fin n → B, ∏ t, f t (x t)) = ∏ t, ∑ x, f t x := by
  classical
  symm
  simpa only [Fintype.piFinset_univ] using
    Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset B)) f

theorem word_complete (V : K → Matrix O I ℂ) (complete : ∑ s, (V s)ᴴ * V s = 1) (n : ℕ) :
    ∑ s, (op V n s)ᴴ * op V n s = 1 := by
  classical
  ext x y
  have comp (i j : I) : (∑ s, ∑ o, star (V s o i) * V s o j) = if i=j then 1 else 0 := by
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrArg (fun M : Matrix I I ℂ => M i j) complete
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,op,star_prod,
    ← Finset.prod_mul_distrib,Matrix.one_apply]
  have inside (s : Fin n → K) : (∑ o : Fin n → O, ∏ t, star (V (s t) (o t) (x t)) * V (s t) (o t) (y t)) =
      ∏ t, ∑ z, star (V (s t) z (x t)) * V (s t) z (y t) :=
        sum_prod (fun t z => star (V (s t) z (x t)) * V (s t) z (y t))
  simp_rw [inside]
  rw [sum_prod (fun t s => ∑ z, star (V s z (x t)) * V s z (y t))]
  simp_rw [comp]
  by_cases h : x=y
  · subst y; simp
  · obtain ⟨t,ht⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero (mem_univ t)
    simp [ht]

def action (V : K → Matrix O I ℂ) (n : ℕ) (X : FlagTensor.Sq (Fin n → I)) :=
  ∑ s, op V n s * X * (op V n s)ᴴ

theorem action_density (V : K → Matrix O I ℂ) (complete : ∑ s, (V s)ᴴ * V s = 1) (n : ℕ)
    (X : FlagTensor.Sq (Fin n → I)) (hp : X.PosSemidef) (ht : X.trace = 1) :
    (action V n X).PosSemidef ∧ (action V n X).trace = 1 := by
  constructor
  · exact Matrix.posSemidef_sum _ fun s _ => hp.mul_mul_conjTranspose_same _
  · have h := congrArg (fun M : FlagTensor.Sq (Fin n → I) => (M*X).trace) (word_complete V complete n)
    simp only [Finset.sum_mul,Matrix.trace_sum,Matrix.one_mul,ht] at h
    simp only [action,Matrix.trace_sum]
    simpa only [Matrix.trace_mul_cycle _ X _] using h

theorem op_append (V : K → Matrix O I ℂ) (m n : ℕ) (s : Fin m → K) (t : Fin n → K) :
    (op V (m+n) (Fin.append s t)).submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n) =
      op V m s ⊗ₖ op V n t := by
  ext ⟨a,b⟩ ⟨x,y⟩
  change (∏ i, V (Fin.append s t i) (Fin.append a b i) (Fin.append x y i)) = _
  rw [Fin.prod_univ_add]
  simp [op, Matrix.kroneckerMap_apply]

theorem action_append (V : K → Matrix O I ℂ) (m n : ℕ)
    (X : FlagTensor.Sq (Fin (m+n) → I)) (u : FlagTensor.Sq (Fin m → I)) (v : FlagTensor.Sq (Fin n → I))
    (huv : X.submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n) = u ⊗ₖ v) :
    (action V (m+n) X).submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n) =
      action V m u ⊗ₖ action V n v := by
  classical
  let e := @Fin.appendEquiv K m n
  have split (s : Fin m → K) (t : Fin n → K) :
      (op V (m+n) (e (s,t)) * X * (op V (m+n) (e (s,t)))ᴴ).submatrix
          (Fin.appendEquiv m n) (Fin.appendEquiv m n) =
      (op V m s * u * (op V m s)ᴴ) ⊗ₖ (op V n t * v * (op V n t)ᴴ) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv (α:=I) m n) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (Fin.appendEquiv (α:=I) m n) _, huv,
      ← Matrix.conjTranspose_submatrix]
    have hK : (op V (m+n) (e (s,t))).submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n) =
        op V m s ⊗ₖ op V n t := op_append V m n s t
    rw [hK, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨a,b⟩ ⟨c,d⟩
  have hsum := Equiv.sum_comp e (fun s =>
    (op V (m+n) s * X * (op V (m+n) s)ᴴ) ((Fin.appendEquiv m n) (a,b)) ((Fin.appendEquiv m n) (c,d)))
  simp only [action,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [← hsum, Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl; intro t _
  apply sum_congr rfl; intro s _
  exact congrArg (fun M : FlagTensor.Sq ((Fin m → O) × (Fin n → O)) => M (a,b) (c,d)) (split s t)

#print axioms word_complete
#print axioms action_append
end
end QECShor.WordKraus
