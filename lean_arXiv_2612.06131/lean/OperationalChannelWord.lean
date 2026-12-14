import WordRates

/-! Coordinate comparison for the arbitrary-block Kraus map. Matrix units
span the entire block, including entangled channel inputs. -/
namespace QECOperational
open Matrix Finset QECShor.WordKraus
open scoped Matrix
noncomputable section
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I]

def coefficient (V : K → Matrix O I ℂ) (i j : I) (a b : O) :=
  ∑ k, V k a i * star (V k b j)

theorem sandwich_unit (V : Matrix O I ℂ) (i j : I) (a b : O) :
    (V * single i j (1:ℂ) * Vᴴ) a b = V a i * star (V b j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [Matrix.conjTranspose_apply]
  · intro l _ hl
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  · simp

theorem action_unit (V : K → Matrix O I ℂ) (n : ℕ)
    (i j : Fin n → I) (a b : Fin n → O) :
    action V n (single i j 1) a b = ∏ l, coefficient V (i l) (j l) (a l) (b l) := by
  classical
  simp only [action,Matrix.sum_apply,sandwich_unit,op,star_prod,← Finset.prod_mul_distrib,coefficient]
  symm
  simpa only [Fintype.piFinset_univ] using
    Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset K))
      (fun l k => V k (a l) (i l) * star (V k (b l) (j l)))

def wordLinear (V : K → Matrix O I ℂ) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℂ →ₗ[ℂ] Matrix (Fin n → O) (Fin n → O) ℂ where
  toFun := action V n
  map_add' X Y := by simp [action,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp [action,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem eq_of_matrix_units {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (F G : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ∀ x y, F (single x y 1) = G (single x y 1)) :
    F = G := by
  apply Matrix.ext_linearMap ℂ
  intro i j
  apply LinearMap.ext
  intro c
  change F (single i j c) = G (single i j c)
  have hh := congrArg (c • ·) (h i j)
  simpa only [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] using hh

theorem word_transport {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (n : ℕ) (ei : A ≃ (Fin n → I)) (eo : B ≃ (Fin n → O))
    (V : K → Matrix O I ℂ) (F : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (units : ∀ x y a b, F (single x y 1) a b =
      ∏ l, coefficient V (ei x l) (ei y l) (eo a l) (eo b l)) (X : Matrix A A ℂ) :
    F X = (action V n (X.submatrix ei.symm ei.symm)).submatrix eo eo := by
  let G := (Matrix.reindexLinearEquiv ℂ ℂ eo.symm eo.symm).toLinearMap.comp
    ((wordLinear V n).comp (Matrix.reindexLinearEquiv ℂ ℂ ei ei).toLinearMap)
  have he : F = G := by
    apply eq_of_matrix_units
    intro i j
    ext a b
    change F (single i j 1) a b =
      action V n ((single i j 1).submatrix ei.symm ei.symm) (eo a) (eo b)
    rw [Matrix.submatrix_single_equiv,Equiv.symm_symm,action_unit,units]
  exact congrArg (fun L : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ => L X) he

#print axioms word_transport
end
end QECOperational
