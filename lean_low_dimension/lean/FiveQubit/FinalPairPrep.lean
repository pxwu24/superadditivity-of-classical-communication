import FiveQubit.FinalPair

/-! Preparation from crossed qudit pairs, at the level of amplitudes. -/
namespace FiveQubit.FinalPair
noncomputable section
open FiveQubit.Geometry Matrix AddChar ZMod Finset
open scoped Matrix
set_option maxHeartbeats 1000000

def bellPair (c x y : F) : ℂ := if y = c*x then Gates.scale 5 else 0

def fourier (x y : F) : ℂ := Gates.scale 5 * stdAddChar (x*y)

def prepare (m : K) : Matrix K K ℂ := Matrix.of fun x y =>
  stdAddChar (m.2*x.1) * stdAddChar (-m.1*y.2) *
    ∑ r : F, ∑ t : F, fourier x.1 r * fourier y.1 t *
      (bellPair 1 y.2 r * bellPair 2 x.2 t)

theorem preparation (m : K) : prepare m = Gates.message m.1 m.2 := by
  ext x y
  simp only [prepare,Gates.message,Matrix.of_apply,bellPair,one_mul,ite_mul,mul_ite,
    mul_zero,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  have h : Gates.scale 5 * Gates.scale 5 = (5:ℂ)⁻¹ := by
    have hs : star (Gates.scale 5) = Gates.scale 5 := by
      simp [Gates.scale]
    simpa only [hs,Nat.cast_ofNat] using Gates.scale_sq 5
  have he : x.1*y.2 + 2*x.2*y.1 + m.2*x.1 - m.1*y.2 =
      m.2*x.1 + -m.1*y.2 + (x.1*y.2 + y.1*(2*x.2)) := by ring
  rw [he]
  simp only [fourier,map_add_eq_mul]
  rw [h]
  linear_combination ((5:ℂ)⁻¹ * stdAddChar (m.2*x.1) * stdAddChar (-m.1*y.2) *
     stdAddChar (x.1*y.2) * stdAddChar (y.1*(2*x.2))) * h

end
end FiveQubit.FinalPair
#print axioms FiveQubit.FinalPair.preparation
