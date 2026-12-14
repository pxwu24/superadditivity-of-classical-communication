import FiveQubit.FinalPair

/-! Explicit computational and quadratic Fourier measurement bases. -/
namespace FiveQubit.FinalPair
noncomputable section
open FiveQubit.Geometry Matrix AddChar ZMod Finset
open scoped Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 2000000

/-- k-th computational vector for zero shift, else the k-th column of G^(w/v) F. -/
def basis (v w : F) : Matrix F F ℂ := Matrix.of fun y k =>
  if v = 0 then if y = k then 1 else 0
  else Gates.scale 5 * stdAddChar ((w/v)*y^2/2 + y*k)

def symbol (v w k : F) := if v = 0 then w*k else -v*k

theorem basis_isometry (v w : F) : (basis v w)ᴴ * basis v w = 1 := by
  ext k l
  by_cases hv : v = 0
  · simp [basis,hv, Matrix.mul_apply, Matrix.one_apply]
    by_cases e : k = l <;> simp [e,eq_comm]
  have h (y : F) : (basis v w)ᴴ k y * basis v w y l =
      (5:ℂ)⁻¹ * stdAddChar ((l-k)*y) := by
    simp only [conjTranspose_apply,basis,of_apply,ite_eq_right hv,star_mul,Gates.star_phase]
    rw [mul_comm _ (star _),mul_mul_mul_comm,Gates.scale_sq, ← map_add_eq_mul,
      show -((w/v)*y^2/2 + y*k) + ((w/v)*y^2/2 + y*l) = (l-k)*y by ring]
    norm_num
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [h, ← Finset.mul_sum,Gates.character_sum,sub_eq_zero]
  by_cases he : k = l
  · subst l; norm_num
  · simp [he,Ne.symm he]

private theorem eigenphase : ∀ v w y k : F, v ≠ 0 →
    weyl v w (y-v) + ((w/v)*(y-v)^2/2 + (y-v)*k) =
      -v*k + ((w/v)*y^2/2 + y*k) := by decide +kernel

theorem read_basis (v w y k : F) :
    (Local.D (v,2*w) 1 * basis v w) y k =
      stdAddChar (symbol v w k) * basis v w y k := by
  have h : 3 * (2*w) = w := (by decide +kernel : ∀ a : F, 3*(2*a) = a) w
  have he (x : F) : y = x + v ↔ y-v = x := sub_eq_iff_eq_add.symm
  rw [Matrix.mul_apply]
  simp only [Local.D,Matrix.of_apply,Gates.singleW,one_mul,h,he,ite_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,ite_true]
  by_cases hv : v = 0
  · subst v
    by_cases hy : y=k
    · subst k; simp [basis,symbol,weyl]
    · simp [basis,hy]
  simp only [basis,Matrix.of_apply,symbol,ite_eq_right hv]
  rw [mul_left_comm, ← map_add_eq_mul, eigenphase _ _ _ _ hv, map_add_eq_mul]
  ring

end
end FiveQubit.FinalPair
#print axioms FiveQubit.FinalPair.basis_isometry
#print axioms FiveQubit.FinalPair.read_basis
