import SingleProjected

/-! A fixed measurement discriminating the uniformly distributed error
label differs from the square-root measurement designed for each known
codeword. Averaging over one orthonormal code basis bounds its success. -/
namespace QECVerification
open Finset Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {n d k : ℕ} [NeZero d] [NeZero k]

def basisSuccess (E : Fin k → Matrix (Fin n) (Fin d) ℂ) (M : Fin k → Physical n)
    (b : Fin d) : ℝ :=
  (∑ i, (((E i)ᴴ * M i * E i) b b).re) / k

theorem fixed_measurement_success (E : Fin k → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (M : Fin k → Physical n)
    (hM : ∀ i, (M i).PosSemidef) (total : ∑ i, M i = 1) :
    ∃ b : Fin d, basisSuccess E M b ≤ (n : ℝ)/(k*d) := by
  have htr (i) : ((E i)ᴴ * M i * E i).trace.re ≤ (M i).trace.re := by
    let P := E i * (E i)ᴴ
    let Q := 1 - P
    have hpp : P * P = P := by
      dsimp [P]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E i)ᴴ (E i), hE, Matrix.one_mul]
    have hqq : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, hpp]
    have hq : Q.IsHermitian := Matrix.isHermitian_one.sub
      (Matrix.posSemidef_self_mul_conjTranspose (E i)).isHermitian
    have h := (Complex.nonneg_iff.mp ((hM i).conjTranspose_mul_mul_same Q).trace_nonneg).1
    rw [hq.eq, Matrix.trace_mul_cycle, hqq] at h
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
    rw [Matrix.trace_mul_cycle]
    linarith
  have hs := Finset.sum_le_sum (s := univ) fun i _ => htr i
  have htotal : (∑ i, (M i).trace.re) = (n : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, total, Matrix.trace_one]
    simp
  rw [htotal] at hs
  have hb : (∑ b, basisSuccess E M b) ≤ (n : ℝ)/k := by
    simp only [basisSuccess, ← Finset.sum_div]
    rw [Finset.sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hs
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin d))) univ_nonempty (fun b _ => h b)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have he : (d : ℝ) * ((n : ℝ)/(k*d)) = n/k := by field_simp
  linarith

theorem fifty_qubit_uniform_ceiling : (2^50 : ℝ)/(2^17 * 2^45) = 1/4096 := by norm_num

#print axioms fixed_measurement_success
end
end QECVerification
