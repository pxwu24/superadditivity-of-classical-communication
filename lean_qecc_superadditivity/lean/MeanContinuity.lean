import MeanGeometry
import MeanIntegration

open Matrix Finset Real MeasureTheory ProbabilityTheory QECHaarTrace QECDetector
open scoped Matrix InnerProductSpace
noncomputable section
namespace QECMean
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)
local notation "m" => Fintype.card D
local notation "Ψ" => Fin 32 → I → G
local notation "X" => Metric.sphere (0:V) 1
local notation "W" => Metric.sphere (0:WeightSpace I) 1

theorem continuous_test_sample :
    Continuous (fun z : Ψ × (W × X) ↦ rayleigh (testMatrix z.1 z.2.1.val) z.2.2.val) := by
  simp_rw [rayleigh_rows]
  unfold rowForm matrixOf
  have hc (a : Fin 32) (i : I) : Continuous (fun z : Ψ × (W×X) ↦ matrixAction (z.1 a i) z.2.2.val) :=
    continuous_matrixAct (fun z : Ψ × (W×X) ↦ z.1 a i) (fun z ↦ z.2.2.val) (by fun_prop) (by fun_prop)
  have hw (i j : I) : Continuous (fun z : Ψ × (W×X) ↦ z.2.1.val.val (i,j)) := by fun_prop
  fun_prop

theorem integrable_angularMoment [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [CompactSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nontrivial (WeightSpace I)] :
    Integrable (fun Q : Ψ ↦ angularMoment Q) (jointLaw μ) := by
  let f := fun z : Ψ × (W×X) ↦ testPoly m (rayleigh (testMatrix z.1 z.2.1.val) z.2.2.val)
  have cp : Continuous (testPoly m) := by unfold testPoly QECBudget.evenSum; fun_prop
  exact integrable_trials (jointLaw μ) (sphereLaw (WeightSpace I)) (sphereLaw V)
    f (cp.comp continuous_test_sample)
end QECMean
