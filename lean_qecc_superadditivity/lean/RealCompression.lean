module
public import Realification
public import Construction
@[expose] public section
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section
namespace QECReal

variable {α κ I : Type*} [Fintype α] [Nonempty α] [Fintype I] [DecidableEq I]

/-- Columns after a uniform control superposition and a controlled operation. -/
def stack (A : α → Matrix I I ℂ) : Matrix (α × I) I ℂ :=
  fun p j => (((Real.sqrt (Fintype.card α))⁻¹ : ℝ) : ℂ) * A p.1 p.2 j

theorem stack_gram (A B : α → Matrix I I ℂ) :
    (stack A)ᴴ * stack B = (Fintype.card α : ℝ)⁻¹ • ∑ a, (A a)ᴴ * B a := by
  let t : ℝ := (Real.sqrt (Fintype.card α))⁻¹
  have hs : (t : ℂ)*(t : ℂ) = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (show t*t = (Fintype.card α : ℝ)⁻¹ by
      simp [t, ← mul_inv, Real.mul_self_sqrt])
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  change (∑ a, ∑ l, star ((t:ℂ)*A a l i) * ((t:ℂ)*B a l j)) = _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l _
  rw [← hs]
  ring

def relativeAverage (Q : α → κ → unitary (Matrix I I ℂ)) (i j : κ) : Matrix I I ℂ :=
  (Fintype.card α : ℝ)⁻¹ • ∑ a, (Q a i : Matrix I I ℂ)ᴴ * (Q a j : Matrix I I ℂ)

def decodedError (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ) :
    Matrix (α × (I ⊕ I)) (I ⊕ I) ℂ :=
  stack (fun a => realify ((Q a ref : Matrix I I ℂ)ᴴ * (Q a i : Matrix I I ℂ)))

/-- In the basis obtained by decoding the five checks, this is precisely
the compression of Uᵢ†Uⱼ to the code. For 32 control strings it is the
average of 32 relative unitaries. -/
theorem decoded_compression (Q : α → κ → unitary (Matrix I I ℂ)) (ref i j : κ) :
    (decodedError Q ref i)ᴴ * decodedError Q ref j = realify (relativeAverage Q i j) := by
  rw [decodedError, decodedError, stack_gram, relativeAverage, realify_average]
  congr 1
  apply sum_congr rfl
  intro a _
  have hc : (Q a ref : Matrix I I ℂ) * (Q a ref : Matrix I I ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self (Q a ref)
  rw [← realify_adj, ← realify_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Q a ref : Matrix I I ℂ), hc, Matrix.one_mul]

theorem relativeAverage_diag (Q : α → κ → unitary (Matrix I I ℂ)) (i : κ) :
    relativeAverage Q i i = 1 := by
  simp [relativeAverage, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_ne_zero]

theorem decoded_isometry (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ) :
    (decodedError Q ref i)ᴴ * decodedError Q ref i = 1 := by
  rw [decoded_compression, relativeAverage_diag, realify_one]

#print axioms decoded_compression
#print axioms decoded_isometry
end QECReal
