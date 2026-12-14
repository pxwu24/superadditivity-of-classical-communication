import QICLean.Algebra.MatrixAux
import Mathlib.Tactic

/-! Dimension bound for any measurement decoding distinct messages with
success at least one half. This also bounds the achievable-rate supremum
when operational capacity is expressed through decoding errors. -/
namespace QECC.Operational
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

theorem density_complement {X : Matrix A A ℂ} (h : X.PosSemidef) (ht : X.trace=1) :
    (1-X).PosSemidef := by
  let U := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  have hs : ∑ i,d i=1 := Complex.ofReal_injective (by
    simpa [d] using h.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
  have he (i : A) : 0≤1-d i := sub_nonneg.mpr
    ((Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq hs)
  let D := diagonal (fun i => (d i:ℂ))
  have hx : X = (U:Matrix A A ℂ)*D*(U:Matrix A A ℂ)ᴴ := h.isHermitian.spectral_theorem
  have hm : (1:Matrix A A ℂ)-D = diagonal (fun i => ((1-d i:ℝ):ℂ)) := by
    ext i j
    by_cases hh : i=j
    · subst j; simp [D]
    · simp [D,hh,diagonal_apply,Matrix.one_apply]
  have hd : (1-D).PosSemidef := hm ▸ (posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast he i)
  have hU : (U:Matrix A A ℂ)*(U:Matrix A A ℂ)ᴴ=1 := Unitary.coe_mul_star_self U
  have hh := hd.mul_mul_conjTranspose_same (U:Matrix A A ℂ)
  simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hU,← hx] using hh

theorem half_success_count (X E : I → Matrix A A ℂ) (hx : ∀ i,(X i).PosSemidef)
    (ht : ∀ i,(X i).trace=1) (he : ∀ i,(E i).PosSemidef) (ho : ∑ i,E i=1)
    (hs : ∀ i,(1/2:ℝ)≤((X i*E i).trace).re) : (Fintype.card I:ℝ) ≤ 2*Fintype.card A := by
  have hi (i : I) : (1/2:ℝ) ≤ (E i).trace.re := by
    have h := (Complex.nonneg_iff.mp ((density_complement (hx i) (ht i)).trace_mul_nonneg (he i))).1
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at h
    linarith [hs i]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [← Complex.re_sum,← Matrix.trace_sum,ho,Matrix.trace_one] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.natCast_re] at h
  linarith

theorem bounded_message_rate {m d n : ℕ} (hm : 0<m) (hd : 0<d) (hn : 0<n)
    (h : (m:ℝ) ≤ 2*(d:ℝ)^n) :
    Real.log (m:ℝ) / Real.log 2 / n ≤ Real.log (d:ℝ)/Real.log 2 + 1 := by
  have hlog := Real.log_le_log (by exact_mod_cast hm) h
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have two : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  have hfrac : (1:ℝ)/n ≤ 1 := (div_le_iff₀ np).mpr (by
    simpa only [one_mul] using (show (1:ℝ) ≤ n by exact_mod_cast hn))
  calc
    _ ≤ (Real.log 2 + n*Real.log (d:ℝ)) / Real.log 2 / n :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog two.le) np.le
    _ = Real.log (d:ℝ)/Real.log 2 + 1/n := by field_simp; ring
    _ ≤ _ := by linarith
end
end QECC.Operational
