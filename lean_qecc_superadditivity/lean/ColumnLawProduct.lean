module
public import ColumnLawAngles
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure

def fractionAt (n : ℕ) (j : Fin n) := betaFraction (n-1-j.val)
instance (n : ℕ) (j : Fin n) : IsProbabilityMeasure (fractionAt n j) := by unfold fractionAt; infer_instance

private theorem prepend_product (n : ℕ) (μ : Fin (n+1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons p.1 p.2)
      ((μ 0).prod (Measure.pi fun j ↦ μ j.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm _
  rw [show (fun j : Fin n ↦ μ ((0 : Fin (n+1)).succAbove j))=(fun j ↦ μ j.succ) by simp] at h
  apply h.congr
  · apply measurable_pi_iff.mpr
    exact fun i ↦ Fin.cases (by simpa using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → _)))
      (fun j ↦ by simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : ℝ × (Fin n → ℝ) → _))) i
  · exact Filter.Eventually.of_forall fun p ↦ Fin.insertNth_zero' p.1 p.2

private theorem alternate {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : A × B × C × D ↦ ((p.1,p.2.2.1),(p.2.1,p.2.2.2)))
      (a.prod (b.prod (c.prod d))) ((a.prod c).prod (b.prod d)) := by
  have mid := (measurePreserving_prodAssoc c b d).comp
    (((measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)).comp
      ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp ((MeasurePreserving.id a).prod mid)

/-- Explicit independence of every beta and phase coordinate at a physical
gate level, indexed in the same order as the printed parameter list. -/
theorem angleLaw_product (n : ℕ) :
    angleLaw n = (Measure.pi (fractionAt n)).prod (Measure.pi fun _ : Fin (n+1) ↦ phase) := by
  induction n with
  | zero =>
    have hp : MeasurePreserving (fun θ ↦ fun _ : Fin 1 ↦ θ) phase (Measure.pi fun _ : Fin 1 ↦ phase) :=
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ phase)).symm _
    rw [angleLaw,Measure.pi_of_empty _ (0 : Fin 0 → ℝ), Measure.dirac_prod,← hp.map_eq,
      Measure.map_map measurable_prodMk_left hp.measurable]
    rfl
  | succ n ih =>
    rw [angleLaw,ih]
    have hc := prepend_product n (fractionAt (n+1))
    have hzero : fractionAt (n+1) 0=betaFraction n := by simp [fractionAt]
    have htail : (fun j : Fin n ↦ fractionAt (n+1) j.succ) = fractionAt n := by
      funext j; unfold fractionAt; congr 1; simp; omega
    rw [hzero,htail] at hc
    have hp := prepend_product (n+1) (fun _ ↦ phase)
    exact ((hc.prod hp).comp (alternate _ _ _ _)).map_eq

end QECC.ColumnLaw
