import FiveQubit.FinalCertificate
import FiveQubit.Reduction

/-!
# Error ceilings on the 48-bit grid and strengthened rates
All bounds are rational. The machine-code implementation and the real
matrix identities must still meet the displayed premises of Checks.
-/
namespace FiveQubit.FinalCertificate
open Finset Gates Real
noncomputable section

/-- Exact nearest rounding, as a signed integer operation. -/
def rounded (z : ℤ) : ℤ :=
  if z ≥ 0 then (z + 140737488355328) / 281474976710656
  else -((-z + 140737488355328) / 281474976710656)

theorem rounding_error (z : ℤ) :
    |281474976710656 * rounded z - z| ≤ 140737488355328 := by
  unfold rounded
  split <;> rw [abs_le] <;> constructor <;> omega

/-- At most 1638 individual signed real products enter a component.
The same statement holds for every subset and every summation order. -/
theorem dot_bound {ι : Type} (s : Finset ι) (x y : ι → ℤ) (hs : s.card ≤ 1638)
    (hx : ∀ i ∈ s, |x i| ≤ 2^57) (hy : ∀ i ∈ s, |y i| ≤ 2^57) :
    ∑ i ∈ s, |x i * y i| < 2^125 := by
  calc
    _ ≤ ∑ _i ∈ s, ((2:ℤ)^57 * 2^57) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hx i hi) (hy i hi) (abs_nonneg _) (by norm_num)
    _ = (s.card : ℤ) * (2^57 * 2^57) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1638 * (2^57 * 2^57) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by norm_num)
    _ < _ := by norm_num

def u : ℝ := 1 / 2^48
def d : ℝ := 1.001
def g : ℝ := 1800*u
def e : ℝ := (800*d+400)*u
def ell : ℝ := (50*d*d+25*(d+1))*u
def aErr : ℝ := 501*ell+1.003*g+819*u
def compressionErr : ℝ := 1.002^2*aErr+503*(2*d+e)*e+(400*1.002+195)*u
def f : ℝ := 30*195*u
def momentErr : ℝ := f*(1+f)^2+53*(2*f+f^2)+(2+f)*195*u+195*u

theorem ceilings :
    819*(1/2^22+u)+1 < d^2 ∧ 500+g < 501 ∧ d+e < 1.002 ∧
    d*d+ell < 1.003 ∧ 501*d*d < 503 ∧
    momentErr < 2226/10^12 ∧ compressionErr < 4487/10^12 ∧
    (390:ℝ)/2^35 < 11351/10^12 ∧ 196*u < 1/10^12 ∧
    momentErr+compressionErr+390/2^35+196*u < 18064/10^12 := by
  norm_num [compressionErr,aErr,e,ell,g,momentErr,f,d,u]

theorem single_bound (h : SDPBound) : 0.805289 ≤ s₁ := by
  apply (le_s₁_iff _).mpr
  intro x hx
  exact of_sdp h (vectorState x hx)

theorem stronger (h : SDPBound) :
    0.001140 < 2 * minOutput phi - minOutput phi₂ ∧
    0.001644 < chi phi₂ - 2 * chi phi ∧
    0.000822 < capacity - chi phi ∧ chi phi < 1.160142 := by
  have h₁ := single_bound h
  have hs : 0.001140 < 2 * minOutput phi - minOutput phi₂ := by
    rw [min_eq_one,min_eq_two]
    linarith only [h₁,s₂_upper,log_five_lt_d9]
  have hp : 0 < log 2 := by linarith only [log_two_gt_d9]
  have hc : 0.001644 < chi phi₂ - 2 * chi phi := by
    rw [gap_identity,lt_div_iff₀ hp]
    linarith only [hs,log_two_lt_d9]
  have hr : chi phi₂ / 2 ≤ capacity := pair_lower _ _
  refine ⟨hs,hc,by linarith only [hc,hr],?_⟩
  rw [chi_eq_one,div_lt_iff₀ hp]
  linarith only [h₁,log_five_lt_d9,log_two_gt_d9]

end
end FiveQubit.FinalCertificate
#print axioms FiveQubit.FinalCertificate.ceilings
#print axioms FiveQubit.FinalCertificate.stronger

