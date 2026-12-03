import GateLocalRules
import GateTwoBlocks
import ListsSignedMoment
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open MeasureTheory Finset Real QECC.ColumnLaw

def signsAt (f : Bool × Bool × ℝ → ℂ) (z : ℝ) : ℂ :=
  (f (false,false,z) + f (false,true,z) + f (true,false,z) + f (true,true,z))/4

theorem rotated_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : Bool × Bool × ℝ → ℂ) (m : Measurable f) {B : ℝ} (hb : ∀ p, ‖f p‖ ≤ B) :
    (∫ p, f p ∂fairSign.prod (fairSign.prod μ)) = ∫ z, signsAt f z ∂μ := by
  have it (e d : Bool) : Integrable (fun z => f (e,d,z)) μ :=
    bounded_integrable _ (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (fun z => hb (e,d,z))
  have prod (e : Bool) : (∫ p, f (e,p) ∂fairSign.prod μ) = ∫ d, ∫ z, f (e,d,z) ∂μ ∂fairSign :=
    integral_prod _ (bounded_integrable _ (m.comp (measurable_const.prodMk measurable_id)) (fun x => hb (e,x)))
  rw [integral_prod _ (bounded_integrable _ m hb)]
  simp_rw [prod, fairSign_complex]
  unfold signsAt
  have ab : Integrable (fun z => f (false,false,z) + f (false,true,z)) μ := (it false false).add (it false true)
  have abc : Integrable (fun z => f (false,false,z) + f (false,true,z) + f (true,false,z)) μ := ab.add (it true false)
  rw [integral_div,integral_add abc (it true true),integral_add ab (it true false),integral_add (it false false) (it false true)]
  ring

end QECC.Construction
