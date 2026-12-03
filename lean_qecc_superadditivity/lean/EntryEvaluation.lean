import ConstructionPolynomial
import RealAverage
import HaarBudget

/-! Evaluation of the formal polynomial variables at the concrete unitary
array and its entrywise conjugate. -/
namespace QECC.Construction
open Matrix MvPolynomial Finset
open scoped Matrix BigOperators
noncomputable section
variable {A I D : Type*} [Fintype A] [Fintype I] [Fintype D] [DecidableEq D] [DecidableEq I]

def entries (Q : A → I → unitary (Matrix D D ℂ)) : EntryVar A I D → ℂ :=
  fun (a,i,u,v,conjugate) => if conjugate then star ((Q a i : Matrix D D ℂ) u v) else (Q a i : Matrix D D ℂ) u v

theorem eval_relative (Q : A → I → unitary (Matrix D D ℂ)) (i j : I) (u v : D) :
    eval (entries Q) (compressedEntry ((Fintype.card A : ℂ)⁻¹) i j u v) =
      QECReal.relativeAverage Q i j u v := by
  simp [compressedEntry, entries, QECReal.relativeAverage, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul]

theorem eval_rayleigh (Q : A → I → unitary (Matrix D D ℂ)) (W : Matrix I I ℂ) (x : D → ℂ) :
    eval (entries Q) (rayleighEntries ((Fintype.card A : ℂ)⁻¹)
      (fun i j u v => W i j * star (x u) * x v)) =
      star x ⬝ᵥ (QECReal.weighted (QECReal.relativeAverage Q) W *ᵥ x) := by
  simp only [rayleighEntries, map_sum, map_mul, eval_C, eval_relative, QECReal.weighted,
    Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  ring

theorem eval_test (Q : A → I → unitary (Matrix D D ℂ)) (W : Matrix I I ℂ) (x : D → ℂ)
    (m : ℕ) (θ : ℝ) (z : ℝ)
    (realValue : star x ⬝ᵥ (QECReal.weighted (QECReal.relativeAverage Q) W *ᵥ x) = (z:ℂ)) :
    eval (entries Q) (haarTest m ((Fintype.card A : ℂ)⁻¹)
      (fun j => (θ : ℂ)^(2*j)/(2*j).factorial)
      (fun i j u v => W i j * star (x u) * x v)) =
      (QECBudget.evenSum (16*m) (θ*z) : ℂ) := by
  simp only [haarTest, map_sum, map_mul, eval_C, map_pow, eval_rayleigh, realValue,
    QECBudget.evenSum, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow]
  apply sum_congr rfl
  intro j _
  ring

theorem eval_trace_penalty (Q : A → I → unitary (Matrix D D ℂ)) :
    eval (entries Q) (tracePenalty ((Fintype.card A : ℂ)⁻¹)
      (fun i j : I => if i=j then 0 else 1)) =
      ((∑ i, ∑ j ∈ univ.erase i, ‖(QECReal.relativeAverage Q i j).trace‖^2 : ℝ) : ℂ) := by
  have adj (i j : I) : (QECReal.relativeAverage Q i j)ᴴ = QECReal.relativeAverage Q j i := by
    simp [QECReal.relativeAverage, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul]
  simp only [tracePenalty, map_sum, map_mul, eval_C, eval_relative, Complex.ofReal_sum,
    Complex.ofReal_pow]
  apply sum_congr rfl; intro i _
  rw [← sum_erase_add univ _ (mem_univ i)]
  simp only [ite_true, zero_mul, add_zero]
  apply sum_congr rfl; intro j hj
  have ne : i ≠ j := (ne_of_mem_erase hj).symm
  rw [if_neg ne, one_mul]
  change (QECReal.relativeAverage Q i j).trace * (QECReal.relativeAverage Q j i).trace = _
  rw [← adj i j, Matrix.trace_conjTranspose]
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]

#print axioms eval_test
#print axioms eval_trace_penalty
end
end QECC.Construction
