module
public import RealCircuit
public import ConstructionCode
import Mathlib.Tactic.FinCases
@[expose] public section
open Matrix Finset QECC.Construction
open scoped Matrix BigOperators
noncomputable section
namespace QECReal

abbrev DataRegister := Mask × Rest

/-- The permutation implemented by a product of the indicated Pauli X gates. -/
def flipIndex (a : Mask) (p : DataRegister) : DataRegister := (p.1 - a, p.2)

theorem flipIndex_invol (a : Mask) (p : DataRegister) : flipIndex a (flipIndex a p) = p := by
  obtain ⟨b,r⟩ := p
  refine Prod.ext ?_ rfl
  funext j
  change b j - a j - a j = b j
  rw [sub_sub]
  have h : a j + a j = 0 := by
    generalize a j = t
    fin_cases t <;> rfl
  rw [h,sub_zero]

def flipMatrix (a : Mask) : Matrix DataRegister DataRegister ℂ :=
  fun p q => if flipIndex a p = q then 1 else 0

theorem flip_square (a : Mask) : flipMatrix a * flipMatrix a = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipIndex a p)]
  · simp [flipMatrix, Matrix.one_apply, flipIndex_invol]
  · intro u _ hu
    simp [flipMatrix, Ne.symm hu]
  · simp

theorem flip_adjoint (a : Mask) : (flipMatrix a)ᴴ = flipMatrix a := by
  ext p q
  have h : flipIndex a q = p ↔ flipIndex a p = q := by
    constructor <;> rintro rfl <;> simp [flipIndex_invol]
  simp [flipMatrix, Matrix.conjTranspose_apply, apply_ite, h]

private theorem root_ne : (Real.sqrt (Fintype.card Mask) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.2 (Nat.cast_pos.mpr Fintype.card_pos))

theorem encoder_action (x : DataRegister → ℂ) (p : Mask × DataRegister) :
    (encoder flipMatrix *ᵥ x) p =
      ((Real.sqrt (Fintype.card Mask) : ℂ))⁻¹ * x (flipIndex p.1 p.2) := by
  rw [encoder, controlled_stack]
  simp [Matrix.mulVec, dotProduct, stack, flipMatrix, mul_ite, ite_mul, Finset.mul_sum]

/-- The normalized circuit encoder has precisely the five-check space as its range. -/
theorem encoder_range :
    Set.range (fun x : DataRegister → ℂ => encoder flipMatrix *ᵥ x) =
      (fiveCheckCode : Set Amplitudes) := by
  ext f
  constructor
  · rintro ⟨x,rfl⟩
    change ∀ j, fixesMask (encoder flipMatrix *ᵥ x) (Pi.single j 1)
    intro j a b z
    simp [encoder_action, flipIndex]
  · intro hf
    let x := (decodeCode ⟨f,hf⟩)
    use fun p => (Real.sqrt (Fintype.card Mask) : ℂ) * x p
    funext p
    obtain ⟨a,b,z⟩ := p
    change (encoder flipMatrix *ᵥ (fun p => (Real.sqrt (Fintype.card Mask) : ℂ) * x p)) (a,b,z) = _
    rw [encoder_action, ← mul_assoc, inv_mul_cancel₀ root_ne, one_mul]
    change f (0,b-a,z) = f (a,b,z)
    simpa using (fixes_all_masks hf a 0 (b-a) z).symm

#print axioms encoder_range
end QECReal
