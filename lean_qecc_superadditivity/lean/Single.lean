import QICLean.Analysis.MatrixSqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! The square-root measurement estimate of Proposition 1(4).
The columns of `V` are the error images of a single codeword. -/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators

namespace QECVerification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix form of `2t - 3t² + t⁴ = (t-1)²(t²+2t)`. -/
theorem sqrt_polynomial_psd {G : Matrix ι ι ℂ} (hg : G.PosSemidef) :
    (CFC.sqrt G + CFC.sqrt G + G * G - (G + G + G)).PosSemidef := by
  let A := CFC.sqrt G
  have ha : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hsq : A * A = G := CFC.sqrt_mul_sqrt_self G hg.nonneg
  have h := ((hg.add ha).add ha).conjTranspose_mul_mul_same (A - 1)
  rw [Matrix.conjTranspose_sub, ha.isHermitian.eq, Matrix.conjTranspose_one] at h
  change (A + A + G * G - (G + G + G)).PosSemidef
  convert h using 1
  rw [← hsq]
  noncomm_ring

/-- Off-diagonal squared overlaps in row `i` of a Gram matrix. -/
noncomputable def rowOverlap (G : Matrix ι ι ℂ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, Complex.normSq (G i j)

theorem sqrt_diagonal_success {G : Matrix ι ι ℂ} (hg : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (i : ι) :
    1 - rowOverlap G i ≤ Complex.normSq (CFC.sqrt G i i) := by
  have hdiag : 0 ≤ (CFC.sqrt G i i).re + (CFC.sqrt G i i).re +
      ((G * G) i i).re - (1 + 1 + 1) := by
    have h := Complex.nonneg_iff.mp ((sqrt_polynomial_psd hg).diag_nonneg (i := i))
    simpa [Matrix.add_apply, Matrix.sub_apply, hd] using h.1
  have hsqdiag : ((G * G) i i).re = 1 + rowOverlap G i := by
    simp only [Matrix.mul_apply, Complex.re_sum]
    have hentry (j : ι) : (G i j * G j i).re = Complex.normSq (G i j) := by
      rw [← hg.isHermitian.apply i j]
      simp [Complex.normSq_apply]
    simp_rw [hentry]
    simp [rowOverlap, hd, add_comm]
  rw [hsqdiag] at hdiag
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg ((CFC.sqrt G i i).re - 1), sq_nonneg (CFC.sqrt G i i).im]

/-- The average diagonal success probability for the positive square root of the Gram matrix. -/
theorem gram_success_lower_bound [Nonempty ι] {G : Matrix ι ι ℂ} (hg : G.PosSemidef)
    (hd : ∀ i, G i i = 1) {C : ℝ} (hc : ∑ i, rowOverlap G i ≤ C ^ 2) :
    1 - C ^ 2 / Fintype.card ι ≤ (∑ i, Complex.normSq (CFC.sqrt G i i)) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => sqrt_diagonal_success hg hd i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  field_simp [hn.ne']
  linarith

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- Columns of the square-root measurement, using the inverse square root on
the support of the frame operator. This definition also covers singular ensembles. -/
noncomputable def measurementColumns (V : Matrix ν ι ℂ) : Matrix ν ι ℂ :=
  (Matrix.posSemidef_self_mul_conjTranspose V).supportInvSqrt * V

omit [DecidableEq ι] in
/-- The rank-one effects of these columns sum to the projection onto the ensemble support. -/
theorem measurement_completeness (V : Matrix ν ι ℂ) :
    measurementColumns V * (measurementColumns V)ᴴ =
      (Matrix.posSemidef_self_mul_conjTranspose V).supportProj := by
  let h := Matrix.posSemidef_self_mul_conjTranspose V
  simp only [measurementColumns, Matrix.conjTranspose_mul, h.supportInvSqrt_isHermitian.eq]
  calc
    _ = h.supportInvSqrt * (V * Vᴴ) * h.supportInvSqrt := by simp [Matrix.mul_assoc]
    _ = _ := h.supportInvSqrt_mul_self_mul_supportInvSqrt

/-- The transition amplitudes of the physical measurement are the entries of the
positive square root of the Gram matrix. -/
theorem measurement_amplitudes (V : Matrix ν ι ℂ) :
    (measurementColumns V)ᴴ * V = CFC.sqrt (Vᴴ * V) := by
  let h := Matrix.posSemidef_self_mul_conjTranspose V
  let g := Matrix.posSemidef_conjTranspose_mul_self V
  have hkill : (1 - h.supportProj) * (V * Vᴴ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h.supportProj_mul_self, sub_self]
  have hPV : h.supportProj * V = V := by
    have hk := (Matrix.mul_self_mul_conjTranspose_eq_zero V _).1 hkill
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hk
    exact hk.symm
  simp only [measurementColumns, Matrix.conjTranspose_mul, h.supportInvSqrt_isHermitian.eq]
  symm
  apply (CFC.sqrt_eq_iff _ _ g.nonneg (h.supportInvSqrt_posSemidef.conjTranspose_mul_mul_same V).nonneg).2
  calc
    _ = Vᴴ * (h.supportInvSqrt * (V * Vᴴ) * h.supportInvSqrt) * V := by simp [Matrix.mul_assoc]
    _ = Vᴴ * h.supportProj * V := by rw [h.supportInvSqrt_mul_self_mul_supportInvSqrt]; rfl
    _ = _ := by rw [Matrix.mul_assoc, hPV]

/-- Proposition 1(4), for arbitrary error-image columns. `hd` is normalization of
each column and `hc` bounds their total squared off-diagonal overlaps. -/
theorem square_root_measurement_success [Nonempty ι] (V : Matrix ν ι ℂ)
    (hd : ∀ i, (Vᴴ * V) i i = 1) {C : ℝ}
    (hc : ∑ i, rowOverlap (Vᴴ * V) i ≤ C ^ 2) :
    1 - C ^ 2 / Fintype.card ι ≤
      (∑ i, Complex.normSq (((measurementColumns V)ᴴ * V) i i)) / Fintype.card ι := by
  rw [measurement_amplitudes]
  exact gram_success_lower_bound (Matrix.posSemidef_conjTranspose_mul_self V) hd hc

#print axioms square_root_measurement_success
#print axioms measurement_completeness

end QECVerification
