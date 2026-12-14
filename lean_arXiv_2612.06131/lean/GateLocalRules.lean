import GateQuadrature
import ListsPhysicalMoments
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open MeasureTheory Finset MvPolynomial QECC.ColumnLaw Real

def phaseValues (θ : ℝ) := localValues (cis θ) (star (cis θ))
def phaseDigit (M v : ℕ) : ℝ := 2*π*v/M
def phaseAverage (M : ℕ) (f : ℝ → ℂ) : ℂ := (∑ v ∈ range M, f (phaseDigit M v))/M

private theorem mixed_cis (θ : ℝ) (a b : ℕ) :
    cis θ ^ a * star (cis θ) ^ b = cis θ ^ ((a:ℤ)-b) := by
  have hn : cis θ ≠ 0 := by intro e; simpa [e] using cis_norm θ
  change _ * ((starRingEnd ℂ) _) ^ _ = _
  rw [← Complex.inv_eq_conj (cis_norm θ), zpow_sub₀ hn]
  simp [div_eq_mul_inv]

theorem phaseDigit_cis (M v : ℕ) :
    cis (phaseDigit M v) = (Complex.exp (2*Real.pi*Complex.I/M))^v := by
  rw [← Complex.exp_nat_mul]
  rw [show ∀ θ : ℝ, cis θ = Complex.exp ((θ:ℂ)*Complex.I) by
    intro θ; simp [cis,Complex.exp_mul_I]]
  congr 1
  unfold phaseDigit
  push_cast
  ring

theorem phase_exact_poly {M : ℕ} (p : MvPolynomial Bool ℂ) (h : p.totalDegree < M) :
    phaseAverage M (fun θ => eval (phaseValues θ) p) =
      ∫ θ, eval (phaseValues θ) p ∂phase := by
  have int (a b : ℕ) : Integrable (fun θ => cis θ^a * star (cis θ)^b) phase := by
    apply (integrable_const (μ:=phase) (1:ℝ)).mono'
    · unfold cis
      fun_prop
    · filter_upwards with θ
      simp [norm_mul,norm_pow,cis_norm]
  unfold phaseAverage phaseValues
  simp_rw [eval_two_variables]
  rw [sum_comm, sum_div, integral_finsetSum _ (fun d _ => (int _ _).const_mul (p.coeff d))]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum, integral_const_mul, mul_div_assoc, physical_phase_mixed _ _ ((power_budget p d hd).trans_lt h)]
  unfold phaseNodeMoment
  simp_rw [mixed_cis,phaseDigit_cis]

def signedValues (c s : ℝ) := localValues (c:ℂ) (s:ℂ)
def fourSigns (f : ℝ → ℝ → ℂ) (z : ℝ) : ℂ :=
  (f (√z) (√(1-z)) + f (√z) (-√(1-z)) + f (-√z) (√(1-z)) + f (-√z) (-√(1-z)))/4
def betaNode (M v : ℕ) : ℝ := (1+Real.cos (nodeAngle M v))/2
def betaWeight (N M j v : ℕ) : ℝ := ((j:ℝ)+1)*(1-betaNode M v)^j * weight N M v
def rotationAverage (N M j : ℕ) (f : ℝ → ℝ → ℂ) : ℂ :=
  ∑ v ∈ range M, (betaWeight N M j v : ℂ) * fourSigns f (betaNode M v)

theorem fourSigns_polynomial (p : MvPolynomial Bool ℂ) (z : ℝ) :
    fourSigns (fun c s => eval (signedValues c s) p) z =
      ∑ d ∈ p.support, p.coeff d * (signMoment (d false) (d true) z : ℂ) := by
  unfold fourSigns signedValues
  simp_rw [eval_two_variables]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro d _
  unfold signMoment
  push_cast
  ring

private theorem signMoment_integrable (j a b : ℕ) :
    Integrable (fun z => (signMoment a b z : ℂ)) (betaFraction j) := by
  have hc : Continuous fun z => (signMoment a b z : ℂ) := by unfold signMoment; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=1)).bddAbove_image hc.norm.continuousOn
  apply (integrable_const (μ:=betaFraction j) B).mono' hc.aestronglyMeasurable
  filter_upwards [beta_interval_ae j] with z hz
  exact hB ⟨z,⟨hz.1.le,hz.2.le⟩,rfl⟩

theorem rotation_exact_poly {N M D : ℕ} (hM : M=2*N+1) (j : ℕ) (p : MvPolynomial Bool ℂ)
    (hp : p.totalDegree ≤ D) (budget : D/2+j<M) :
    rotationAverage N M j (fun c s => eval (signedValues c s) p) =
      ∫ z, fourSigns (fun c s => eval (signedValues c s) p) z ∂betaFraction j := by
  unfold rotationAverage
  simp_rw [fourSigns_polynomial]
  simp_rw [mul_sum]
  rw [sum_comm,integral_finsetSum _ (fun d _ => (signMoment_integrable j _ _).const_mul (p.coeff d))]
  apply sum_congr rfl
  intro d hd
  rw [integral_const_mul,integral_complex_ofReal,
    physical_rotation_moment hM _ _ _ D ((power_budget p d hd).trans hp) budget]
  unfold rotationNodeMoment
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  unfold betaWeight betaNode
  push_cast
  ring

#print axioms phase_exact_poly
#print axioms rotation_exact_poly
end QECC.Construction
