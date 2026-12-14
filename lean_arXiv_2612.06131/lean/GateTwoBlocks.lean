import ListsHybrid
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open MeasureTheory Function

theorem bounded_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) {B : ℝ} (bound : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const (μ:=μ) B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall bound)

theorem replace_update {n : ℕ} {X : Type*} [MeasurableSpace X] [Inhabited X]
    (μ ν : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : (Fin n → X) → ℂ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (sections : ∀ i x, (∫ t, f (update x i t) ∂μ i) = ∫ t, f (update x i t) ∂ν i) :
    (∫ x, f x ∂Measure.pi μ) = ∫ x, f x ∂Measure.pi ν := by
  cases n with
  | zero =>
    have eq : μ=ν := funext fun i => Fin.elim0 i
    rw [eq]
  | succ n =>
    apply independent_gate_replacement μ ν f (fun _ => bounded_integrable _ hf hB)
    intro i t
    simpa only [Fin.update_insertNth] using sections i (i.insertNth default t)

theorem replace_two_blocks {n m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Inhabited X] [Inhabited Y] (μ ν : Fin n → Measure X) (σ τ : Fin m → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (σ i)] [∀ i, IsProbabilityMeasure (τ i)]
    (f : (Fin n → X) × (Fin m → Y) → ℂ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (left : ∀ i x y, (∫ t, f (update x i t,y) ∂μ i) = ∫ t, f (update x i t,y) ∂ν i)
    (right : ∀ i x y, (∫ t, f (x,update y i t) ∂σ i) = ∫ t, f (x,update y i t) ∂τ i) :
    (∫ x, f x ∂(Measure.pi μ).prod (Measure.pi σ)) =
      ∫ x, f x ∂(Measure.pi ν).prod (Measure.pi τ) := by
  have l (y : Fin m → Y) := replace_update μ ν (fun x => f (x,y))
    (hf.comp (measurable_id.prodMk measurable_const)) (fun x => hB (x,y)) (fun i x => left i x y)
  have r (x : Fin n → X) := replace_update σ τ (fun y => f (x,y))
    (hf.comp (measurable_const.prodMk measurable_id)) (fun y => hB (x,y)) (fun i y => right i x y)
  calc
    _ = ∫ y, ∫ x, f (x,y) ∂Measure.pi μ ∂Measure.pi σ := integral_prod_symm _ (bounded_integrable _ hf hB)
    _ = ∫ y, ∫ x, f (x,y) ∂Measure.pi ν ∂Measure.pi σ := by simp_rw [l]
    _ = ∫ z, f z ∂(Measure.pi ν).prod (Measure.pi σ) := (integral_prod_symm _ (bounded_integrable _ hf hB)).symm
    _ = ∫ x, ∫ y, f (x,y) ∂Measure.pi σ ∂Measure.pi ν := integral_prod _ (bounded_integrable _ hf hB)
    _ = ∫ x, ∫ y, f (x,y) ∂Measure.pi τ ∂Measure.pi ν := by simp_rw [r]
    _ = _ := (integral_prod _ (bounded_integrable _ hf hB)).symm

end QECC.Construction
