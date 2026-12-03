module
public import RealCompression
@[expose] public section
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section
namespace QECReal
variable {α κ I : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype I] [DecidableEq I]

/-- The controlled matrix whose block in control state a is F a. -/
def controlled (F : α → Matrix I I ℂ) : Matrix (α × I) (α × I) ℂ :=
  fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

theorem controlled_stack (F G : α → Matrix I I ℂ) :
    controlled F * stack G = stack (fun a => F a * G a) := by
  ext ⟨a,i⟩ j
  simp [controlled, stack, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul,
    Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

theorem controlled_gram (F : α → Matrix I I ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1) :
    (controlled F)ᴴ * controlled F = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have h (a : α) := congrArg (fun M : Matrix I I ℂ => M i j) (hF a)
  by_cases hab : a = b
  · subst b
    simpa [controlled, Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, mul_ite, apply_ite] using h a
  · simp [controlled, Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul, mul_ite, apply_ite, hab, Ne.symm hab]

/-- Encoding the code by the controlled flips after preparing the uniform control state. -/
def encoder (F : α → Matrix I I ℂ) := controlled F * stack (fun _ : α => (1 : Matrix I I ℂ))

def physicalError (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ)
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) :=
  controlled (fun a => realify ((Q a ref : Matrix I I ℂ)ᴴ * (Q a i : Matrix I I ℂ)) * F a)

theorem physical_error_isometry (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ)
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1) :
    (physicalError Q ref i F)ᴴ * physicalError Q ref i F = 1 := by
  apply controlled_gram
  intro a
  let V := (star (Q a ref)) * Q a i
  have h : (realify (V : Matrix I I ℂ))ᴴ * realify (V : Matrix I I ℂ) = 1 :=
    realify_isometry _ (Unitary.coe_star_mul_self V)
  change (realify (V : Matrix I I ℂ) * F a)ᴴ * (realify (V : Matrix I I ℂ) * F a) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (realify (V : Matrix I I ℂ))ᴴ,
    h, Matrix.one_mul, hF]

/-- The product of the paper's controlled errors and the encoding isometry. -/
theorem physical_error_on_code (Q : α → κ → unitary (Matrix I I ℂ)) (ref i : κ)
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, F a * F a = 1) :
    physicalError Q ref i F * encoder F = decodedError Q ref i := by
  rw [physicalError, encoder, controlled_stack, controlled_stack]
  simp [decodedError, Matrix.mul_assoc, hF]

#print axioms physical_error_on_code
end QECReal
