import RealAverage
import ConstructionCap
import HaarBudget
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Finset Matrix MeasureTheory Metric Set WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace QECDetector
variable {κ : Type*} [Fintype κ]

def weightSubspace (κ : Type*) [Fintype κ] : Submodule ℝ (EuclideanSpace ℂ (κ × κ)) where
  carrier := {w | (∀ i j, star (w (j,i)) = w (i,j)) ∧ ∀ i, w (i,i) = 0}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩; exact ⟨by simpa [hx,hy], by simp [dx,dy]⟩
  smul_mem' := by rintro r x ⟨hx,dx⟩; exact ⟨by simp [Complex.real_smul, hx, mul_comm], by simp [dx]⟩

abbrev WeightSpace (κ : Type*) [Fintype κ] := ↥(weightSubspace κ)
def matrixOf (w : WeightSpace κ) : Matrix κ κ ℂ := fun i j => w.val (i,j)
theorem weight_hermitian (w : WeightSpace κ) : (matrixOf w).IsHermitian :=
  Matrix.IsHermitian.ext w.property.1

theorem norm_matrixOf (w : WeightSpace κ) : ‖QECVerification.flatHS (matrixOf w)‖ = ‖w‖ := rfl

theorem sphere_admissible [DecidableEq κ] (w : sphere (0 : WeightSpace κ) 1) :
    QECVerification.admissible (matrixOf w.val) :=
  ⟨weight_hermitian _, w.val.property.2, (norm_matrixOf _).trans (by simp)⟩

theorem sphere_surjective [DecidableEq κ] {W : Matrix κ κ ℂ}
    (h : QECVerification.admissible W) : ∃ w : sphere (0 : WeightSpace κ) 1, matrixOf w.val = W := by
  let v : WeightSpace κ := ⟨QECVerification.flatHS W, h.1.apply, h.2.1⟩
  exact ⟨⟨v, by rw [mem_sphere_zero_iff_norm]; exact h.2.2⟩, rfl⟩

theorem weight_dimension [LinearOrder κ] :
    Module.finrank ℝ (WeightSpace κ) ≤ Fintype.card κ ^ 2 := by
  let L : WeightSpace κ →ₗ[ℝ] (κ × κ → ℝ) :=
    { toFun := fun w p => if p.1 ≤ p.2 then (w.val p).re else (w.val p).im
      map_add' := by intro x y; ext p; by_cases h : p.1 ≤ p.2 <;> simp [h]
      map_smul' := by intro c w; ext p; by_cases h : p.1 ≤ p.2 <;> simp [h, Complex.real_smul] }
  have hi : Function.Injective L := by
    intro v w h
    apply Subtype.ext
    ext ⟨i,j⟩
    have f := congrFun h (i,j)
    have g := congrFun h (j,i)
    have hv := v.property.1 i j
    have hw := w.property.1 i j
    by_cases he : i=j
    · subst j; simp [v.property.2, w.property.2]
    · rcases lt_or_gt_of_ne he with hlt|hlt
      · simp [L, hlt.le, not_le.mpr hlt] at f g
        exact Complex.ext f (by simpa [←hv, ←hw] using congrArg Neg.neg g)
      · simp [L, hlt.le, not_le.mpr hlt] at f g
        exact Complex.ext (by simpa [←hv, ←hw] using g) f
  simpa [Module.finrank_pi, Fintype.card_prod, pow_two] using L.finrank_le_finrank_of_injective hi

section Sphere
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Probability surface measure: the angular component of additive Haar measure,
normalized by its total mass. -/
def sphereLaw : Measure (sphere (0:E) 1) :=
  let s := ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E).toSphere
  (s univ)⁻¹ • s

instance [Nontrivial E] : IsProbabilityMeasure (sphereLaw E) := by
  constructor
  let μ := ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E).toSphere
  have hn : μ univ ≠ 0 := by simpa only [ne_eq, Measure.measure_univ_eq_zero] using
    (Measure.toSphere_ne_zero ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E))
  exact ENNReal.inv_mul_cancel hn (measure_ne_top μ univ)

theorem sphere_cap [Nontrivial E] (v : sphere (0:E) 1) :
    (1/1001:ℝ) ^ Module.finrank ℝ E ≤ (sphereLaw E).real (ball v (1/500)) := by
  let μ := ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E).toSphere
  have hn : μ univ ≠ 0 := by simpa only [ne_eq, Measure.measure_univ_eq_zero] using
    (Measure.toSphere_ne_zero ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E))
  have h := QECC.Construction.haar_cap_probability ((stdOrthonormalBasis ℝ E).toBasis.addHaar : Measure E) v
  change ENNReal.ofReal ((1/1001:ℝ) ^ Module.finrank ℝ E) * μ univ ≤ μ (ball v (1/500)) at h
  have g := mul_le_mul_of_nonneg_right h (show (0:ℝ≥0∞) ≤ (μ univ)⁻¹ from bot_le)
  change _ ≤ (((μ univ)⁻¹ * μ (ball v (1/500))).toReal)
  apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp
  rwa [mul_assoc, ENNReal.mul_inv_cancel hn (measure_ne_top μ univ), mul_one,
    mul_comm (μ (ball v (1/500)))] at g
end Sphere
end QECDetector




