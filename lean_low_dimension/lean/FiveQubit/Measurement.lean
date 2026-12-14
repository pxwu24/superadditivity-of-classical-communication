import FiveQubit.Local

/-!
# Separate measurements and the induced classical channel
With both flags fixed, the receiver chooses two projective measurements,
one on each retained qudit. Their summed outcome equals the selected
linear functional of the message. Its ordinary Shannon mutual information
is calculated for the uniform 25-message ensemble.
-/
noncomputable section
namespace FiveQubit.Measurement
open FiveQubit.Geometry FiveQubit.Readout FiveQubit.Local ZMod AddChar Finset
open scoped Matrix Kronecker

def E (u v : K) (c d : F) := P u c ⊗ₖ P v d

theorem E_sum (u v : K) : (∑ c, ∑ d, E u v c d) = 1 := by
  have one : (1:Matrix F F ℂ) ⊗ₖ (1:Matrix F F ℂ) = 1 := Matrix.one_kronecker_one
  rw [← one]
  ext y x
  simp only [Matrix.sum_apply, E, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [← Matrix.sum_apply, P_sum]

theorem E_eigen (u v : K) (c d a : F) :
    E u v c d * W (scale a u) (scale a v) = stdAddChar (a*(c+d)) • E u v c d := by
  have h : W (scale a u) (scale a v) = D u a ⊗ₖ D v a := by
    ext y x
    rw [Gates.W_product]
    rfl
  unfold E
  rw [h, ← Matrix.mul_kronecker_mul, P_eigen, P_eigen, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, ← map_add_eq_mul, mul_add]

theorem E_rho (u v w : K) (c d : F) :
    E u v c d * rho u v w =
      if c+d = Geometry.read u w then (5:ℂ)⁻¹ • E u v c d else 0 := by
  unfold rho
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_smul_comm, E_eigen, smul_smul, ← map_add_eq_mul,
    show ∀ a, -a * Geometry.read u w + a*(c+d) = (c+d-Geometry.read u w)*a by intro; ring]
  rw [← sum_smul, Gates.character_sum]
  by_cases h : c+d = Geometry.read u w
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h, Nat.cast_ofNat,
      smul_smul, show (25:ℂ)⁻¹ * 5 = (5:ℂ)⁻¹ by norm_num]
  · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h, zero_smul, smul_zero]

/-- The sum of the Born probabilities for local pairs with prescribed sum. -/
def probability (i j : Flag) (w : K) (b : F) : ℂ :=
  ∑ c, ∑ d, if c+d=b then
    (E (key i j) (partner i j) c d * (Gates.pair (Gates.word w) (i,j)).mat).trace
    else 0

theorem deterministic (i j : Flag) (w : K) (b : F) :
    probability i j w b = if Geometry.read (key i j) w = b then 1 else 0 := by
  let R := (Gates.pair (Gates.word w) (i,j)).mat
  let f := E (key i j) (partner i j)
  have hs : ∑ c, ∑ d, (f c d * R).trace = 1 := by
    simp_rw [← Matrix.trace_sum, ← Finset.sum_mul]
    unfold f
    rw [E_sum, Matrix.one_mul]
    exact State.tr_one _
  have off (c d : F) (h : c+d ≠ Geometry.read (key i j) w) : (f c d * R).trace = 0 := by
    unfold f R
    rw [Joint.pair_output, selected, E_rho, ite_eq_right h, Matrix.trace_zero]
  unfold probability
  by_cases h : Geometry.read (key i j) w = b
  · rw [ite_eq_left h, ← hs]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    by_cases hb : c+d=b
    · exact ite_eq_left hb
    · rw [ite_eq_right hb, off c d (fun hc => hb (hc.trans h))]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => ?_))
    by_cases hb : c+d=b
    · rw [ite_eq_left hb]
      exact off c d (fun hc => h (hc.symm.trans hb))
    · exact ite_eq_right hb

/-- Conditional probabilities averaged over the uniform message. -/
def marginal (i j : Flag) (b : F) : ℝ :=
  (∑ w : K, (probability i j w b).re) / 25

theorem uniform (i j : Flag) (b : F) : marginal i j b = 1/5 := by
  unfold marginal
  simp only [deterministic, apply_ite Complex.re, Complex.one_re, Complex.zero_re]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (Finset.univ.filter fun w => Geometry.read (key i j) w = b).card = 5 := by
    rw [← Fintype.card_subtype]
    exact read_five (dir i j) b
  rw [h]
  norm_num

/-- Classical Shannon mutual information, in bits, between the uniformly
distributed message and the summed local outcomes conditional on both flags. -/
def info (i j : Flag) : ℝ :=
  ((∑ b : F, Real.negMulLog (marginal i j b)) -
    (∑ w : K, ∑ b : F, Real.negMulLog (probability i j w b).re) / 25) / Real.log 2

theorem log_five (i j : Flag) : info i j = Real.log 5 / Real.log 2 := by
  have hz (w : K) (b : F) : Real.negMulLog (probability i j w b).re = 0 := by
    rw [deterministic]
    split <;> simp [Real.negMulLog_def]
  unfold info
  simp only [hz, sum_const_zero, zero_div, sub_zero]
  simp only [uniform, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_ofNat, Real.negMulLog_def, one_div, Real.log_inv]
  ring

theorem mean_info :
    ((∑ i : Flag, ∑ j : Flag, info i j) / 36) = Real.log 5 / Real.log 2 := by
  simp only [log_five, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

#print axioms deterministic
#print axioms uniform
#print axioms mean_info
end FiveQubit.Measurement

