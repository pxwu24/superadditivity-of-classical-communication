module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.Unique
@[expose] public section
namespace QECMean
open Set Matrix TopologicalSpace MeasureTheory MeasureTheory.Measure
noncomputable section
variable (I : Type*) [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "G" => unitary M

/-- Use the Borel structure of the finite-dimensional matrix group. -/
scoped instance matrixMeasurable : MeasurableSpace M := borel M
scoped instance matrixBorel : BorelSpace M := ⟨rfl⟩
scoped instance unitarySecondCountable : SecondCountableTopology G :=
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (I → I → ℂ))
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

scoped instance unitaryCompact : CompactSpace G := by
  let K : Set M := univ.pi fun _ ↦ univ.pi fun _ ↦ Metric.closedBall (0:ℂ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0:ℂ) 1
  apply isCompact_iff_compactSpace.mp
  apply hK.of_isClosed_subset isClosed_unitary
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

def haarLaw : Measure G := haarMeasure (⊤ : PositiveCompacts G)

instance haarLaw_normalized : IsProbabilityMeasure (haarLaw I) := by
  exact ⟨haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))⟩

instance haarLaw_haar : (haarLaw I).IsHaarMeasure := by unfold haarLaw; infer_instance

instance haarLaw_right : (haarLaw I).IsMulRightInvariant where
  map_mul_right_eq_self u := by
    let f := fun v : G ↦ v*u
    have hf : Measurable f := (continuous_id.mul_const u).measurable
    letI : IsProbabilityMeasure ((haarLaw I).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact isHaarMeasure_eq_of_isProbabilityMeasure ((haarLaw I).map f) (haarLaw I)

#print axioms haarLaw_right
end
end QECMean
