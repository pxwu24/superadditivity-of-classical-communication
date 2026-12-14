import FiveQubit.FinalGateWeyl
import FiveQubit.Twirl

/-! Weyl multiplication, adjoints, powers, trace and the full matrix twirl,
in the convention of the supplementary material. -/
noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset ZMod AddChar
open scoped Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem W_apply (q p y h : F) : W q p y h =
    if y = h+q then stdAddChar (Geometry.weyl q p h) else 0 := rfl

theorem W_eq_P (q p : F) : W q p = Twirl.P (q,p) := by
  apply Matrix.ext
  intro y h
  simp only [W_apply,Twirl.P,Matrix.of_apply,sub_eq_iff_eq_add]

theorem W_unitary (q p : F) : (W q p)ᴴ * W q p = 1 := by
  rw [W_eq_P,Twirl.P_unitary]

theorem W_zero : W 0 0 = 1 := by
  apply Matrix.ext
  intro y h
  simp [W_apply,Geometry.weyl,Matrix.one_apply]

theorem W_mul (q p q' p' : F) :
    W q p * W q' p' = stdAddChar ((p*q'-q*p')/2) • W (q+q') (p+p') := by
  have h2 : (2:F) ≠ 0 := by decide
  have ew (q p x : F) : Geometry.weyl q p x = p*(x+q/2) := by
    unfold Geometry.weyl
    rw [div_eq_mul_inv,show (2:F)⁻¹=3 by decide +kernel]
    ring
  apply Matrix.ext
  intro y h
  rw [Matrix.mul_apply, sum_eq_single (h+q'),Matrix.smul_apply,smul_eq_mul]
  · have hp : Geometry.weyl q p (h+q') + Geometry.weyl q' p' h =
        (p*q'-q*p')/2 + Geometry.weyl (q+q') (p+p') h := by
      rw [ew,ew,ew]
      field_simp
      ring
    simp only [W_apply, ite_true, show h+q'+q = h+(q+q') by ring,
      ite_mul, mul_ite, mul_zero, zero_mul, ← map_add_eq_mul, hp]
  · intro r _ hr
    simp only [W_apply,ite_eq_right hr,mul_zero]
  · simp

theorem W_adjoint (q p : F) : (W q p)ᴴ = W (-q) (-p) := by
  have h : W q p * W (-q) (-p) = 1 := by
    rw [W_mul,show p*(-q)-q*(-p) = 0 by ring,zero_div,map_zero_eq_one,
      add_neg_cancel,add_neg_cancel,W_zero,one_smul]
  calc
    _ = (W q p)ᴴ * (W q p * W (-q) (-p)) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,W_unitary,Matrix.one_mul]

theorem W_pow (q p : F) (a : ℕ) : W q p ^ a = W (a*q) (a*p) := by
  induction a with
  | zero => simp [W_zero]
  | succ a ih =>
    rw [pow_succ,ih,W_mul,show (a:F)*p*q-a*q*p = 0 by ring,zero_div,map_zero_eq_one,
      one_smul,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]

theorem W_trace (q p : F) :
    (W q p).trace = if q=0 ∧ p=0 then 5 else 0 := by
  by_cases h : q=0
  · subst q
    simp only [Matrix.trace,Matrix.diag_apply,W_apply,Geometry.weyl,
      mul_zero,add_zero,ite_true,character_sum,Nat.cast_ofNat,true_and]
  · have hx (x : F) : ¬ x=x+q := by simpa using h
    simp [Matrix.trace,Matrix.diag_apply,W_apply,hx,h]

theorem W_twirl (Y : Matrix F F ℂ) :
    (25 : ℂ)⁻¹ • (∑ u : Site, W u.1 u.2 * Y * (W u.1 u.2)ᴴ) =
      (Y.trace / 5) • (1 : Matrix F F ℂ) := by
  apply Matrix.ext
  intro b c
  simp only [Fintype.sum_prod_type,Matrix.sum_apply,W_eq_P,Twirl.P_entry,← Finset.sum_mul,
    character_sum,Nat.cast_ofNat,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : b=c
  · subst c
    have he := Equiv.sum_comp (Equiv.subLeft b) (fun k : F => Y k k)
    change (∑ q : F, Y (b - q) (b - q)) = Y.trace at he
    simp only [sub_self,ite_true,← Finset.mul_sum,he]
    ring
  · simp [h,sub_ne_zero.mpr h]

end FiveQubit.FinalGate
