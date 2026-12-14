import FiveQubit.FinalGate

/-! The symplectic transformation for the Clifford which generates the flags. -/

noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset ZMod AddChar
open scoped Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The one-site Weyl operator, with the momentum in the Letter's units. -/
def W (q p : F) : Matrix F F ℂ := Matrix.of (singleW (q,p))

theorem Clifford (q p : F) : J * W q p * Jᴴ = W (3*q+2*p) (4*q+3*p) := by
  have hJ : J^1 = gate (ofFin (idx 1)) := power 1
  rw [pow_one] at hJ
  have w (a b y h : F) : W a b y h =
      if y = h+a then stdAddChar (Geometry.weyl a b h) else 0 := rfl
  have action : J * W q p = W (3*q+2*p) (4*q+3*p) * J := by
    apply Matrix.ext
    intro y h
    let a := 3*q+2*p
    let b := 4*q+3*p
    let j := y-a
    have hy : y = j+a := (sub_add_cancel y a).symm
    have hy' (r : F) : y = r+(3*q+2*p) ↔ r = j := by
      change y = r+a ↔ r = j
      rw [hy,add_left_inj,eq_comm]
    simp only [Matrix.mul_apply,w,hy',mul_ite,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',mem_univ,ite_true]
    have hmul : ∀ q p : F,
        Geometry.mul (Geometry.bar (Geometry.flag (idx 1))) (q,p/2) =
          (3*q+2*p,(4*q+3*p)/2) := by decide +kernel
    have two : ∀ x : F, 2*(x/2) = x := by decide +kernel
    have H := gate_cov (idx 1) (q,p/2) j h
    simp only [hmul q p,two,← hJ] at H
    exact (congrArg (fun x => J x (h+q) * stdAddChar (Geometry.weyl q p h)) hy).trans H
  rw [action,Matrix.mul_assoc,mul_eq_one_comm.mp J_isometry, Matrix.mul_one]

end FiveQubit.FinalGate
