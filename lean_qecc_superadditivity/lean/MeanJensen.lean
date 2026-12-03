module

public import MeanForm

public import MeanRadius
public import Radial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Finset Matrix WithLp Real
open scoped Matrix InnerProductSpace
noncomputable section
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)

private theorem int_norm :
    Integrable (fun z : V ↦ ‖z‖) (standardLaw D) := by
  have h := radial_moment D 1
  simp only [pow_one, Nat.cast_one] at h
  by_contra hn
  rw [integral_undef hn] at h
  have hm : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hm)).ne' h.symm

theorem jensen_row (W : Matrix I I ℂ) (hd : ∀ i, W i i = 0) (y : I→V) (t : ℝ)
    (hi : Integrable (fun r : I → V ↦ exp (t * rowForm W (fun i ↦ ‖r i‖ • y i)))
      (Measure.pi fun _ : I ↦ standardLaw D)) :
    exp (t * (∫ r : V, ‖r‖ ∂standardLaw D)^2 * rowForm W y) ≤
      ∫ r : I → V, exp (t * rowForm W (fun i ↦ ‖r i‖ • y i)) ∂Measure.pi fun _ : I ↦ standardLaw D := by
  let ν := Measure.pi (fun _ : I ↦ standardLaw D)
  let R (i : I) (r : I → V) := ‖r i‖
  let a := ∫ r : V, ‖r‖ ∂standardLaw D
  let c (i j : I) := (W i j * inner ℂ (y i) (y j)).re
  have iR (i : I) : Integrable (R i) ν := integrable_comp_eval int_norm
  have iid : iIndepFun R ν := iIndepFun_pi fun _ ↦ continuous_norm.aemeasurable
  have mean (i : I) : (∫ r, R i r ∂ν) = a := integral_comp_eval continuous_norm.aestronglyMeasurable
  let f (i j : I) (r : I → V) := c i j * (R i r * R j r)
  have point (r : I → V) : rowForm W (fun i ↦ ‖r i‖ • y i) = ∑ i, ∑ j, f i j r := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change (W i j * inner ℂ (‖r i‖ • y i) (‖r j‖ • y j)).re = _
    rw [← Complex.coe_smul (‖r i‖) (y i), ← Complex.coe_smul (‖r j‖) (y j),
      inner_smul_left, inner_smul_right]
    simp [f,c,R, Complex.mul_re, Complex.mul_im]
    ring
  have entry (i j : I) : Integrable (f i j) ν ∧ (∫ r, f i j r ∂ν) = c i j * a^2 := by
    by_cases h : i=j
    · subst j; simp [f,c,hd]
    · have ind := iid.indepFun h
      refine ⟨(ind.integrable_mul (iR _) (iR _)).const_mul _, ?_⟩
      have hmul := ind.integral_mul_eq_mul_integral (iR i).aestronglyMeasurable (iR j).aestronglyMeasurable
      rw [mean,mean] at hmul
      change (∫ ω, c i j * ((R i * R j) ω) ∂ν) = _
      rw [integral_const_mul,hmul,pow_two]
  have iZ : Integrable (fun r ↦ rowForm W (fun i ↦ ‖r i‖ • y i)) ν := by
    simp_rw [point]; exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (entry i j).1
  have mZ : (∫ r : I → V, rowForm W (fun i ↦ ‖r i‖ • y i) ∂ν) = a^2*rowForm W y := by
    simp_rw [point]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (entry i j).1)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ (entry _ j).1), fun i j ↦ (entry i j).2, ← Finset.sum_mul]
    rw [mul_comm]; rfl
  have jensen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (iZ.const_mul t) hi
  rw [integral_const_mul, mZ, ← mul_assoc] at jensen
  exact jensen

end
end QECMean
