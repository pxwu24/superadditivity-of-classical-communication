module
public import ColumnLawFull
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure QECMean
open scoped QECMean

/-- A complete sample contains a separate sign, angle and beta array at
each level of the physical recursion. Dimension n+1 is indexed by n. -/
def Parameters : ℕ → Type
  | 0 => Signs 0 × Angles 0
  | n+1 => (Signs (n+1) × Angles (n+1)) × Parameters n

instance parameterSpace : (n : ℕ) → MeasurableSpace (Parameters n)
  | 0 => inferInstanceAs (MeasurableSpace (Signs 0 × Angles 0))
  | n+1 => @Prod.instMeasurableSpace _ _ inferInstance (parameterSpace n)

def parameterLaw : (n : ℕ) → Measure (Parameters n)
  | 0 => (signLaw 0).prod (angleLaw 0)
  | n+1 => ((signLaw (n+1)).prod (angleLaw (n+1))).prod (parameterLaw n)

instance parameter_probability (n : ℕ) : IsProbabilityMeasure (parameterLaw n) := by
  induction n with
  | zero => change IsProbabilityMeasure ((signLaw 0).prod (angleLaw 0)); infer_instance
  | succ n ih =>
    letI := ih
    change IsProbabilityMeasure (((signLaw (n+1)).prod (angleLaw (n+1))).prod (parameterLaw n))
    infer_instance

def construct : (n : ℕ) → Parameters n → U (Fin (n+1))
  | 0,p => sampleLayer 0 p
  | n+1,p => sampleLayer (n+1) p.1 * finComplement (n+1) (construct n p.2)

/-- Pushing the literal circuit map forward from its independent inputs
produces Haar measure, with no hypotheses on its column or its moments. -/
theorem construct_is_haar (n : ℕ) :
    MeasurePreserving (construct n) (parameterLaw n) (haarLaw (Fin (n+1))) := by
  induction n with
  | zero =>
    refine ⟨measurable_sampleLayer 0,?_⟩
    change layerLaw 0 = _
    rw [← first_level_only_phase,continuous_circuit_is_haar]
  | succ n ih =>
    have hs : MeasurePreserving (sampleLayer (n+1)) ((signLaw (n+1)).prod (angleLaw (n+1)))
        (layerLaw (n+1)) := ⟨measurable_sampleLayer _,rfl⟩
    have hp := hs.prod ih
    have hstep : MeasurePreserving (fun p : U (Fin (n+2)) × U (Fin (n+1)) ↦
        p.1 * finComplement (n+1) p.2) ((layerLaw (n+1)).prod (haarLaw (Fin (n+1))))
        (haarLaw (Fin (n+2))) :=
      ⟨(continuous_fst.mul ((continuous_finComplement _).comp continuous_snd)).measurable,
        fin_haar_extension _ _ _ (layer_column_haar (n+1))⟩
    exact hstep.comp hp

/-- All the Q(a,i) in the paper are simultaneously independent Haar
unitaries when independent complete parameter arrays are supplied. -/
theorem independent_circuits_are_haar (J : Type*) [Fintype J] (n : ℕ) :
    MeasurePreserving (fun p : J → Parameters n ↦ fun j ↦ construct n (p j))
      (Measure.pi fun _ : J ↦ parameterLaw n) (Measure.pi fun _ : J ↦ haarLaw (Fin (n+1))) :=
  measurePreserving_pi _ _ (fun _ ↦ construct_is_haar n)

theorem independent_circuit_array (A I : Type*) [Fintype A] [Fintype I] (n : ℕ) :
    MeasurePreserving (fun p : A → I → Parameters n ↦ fun a i ↦ construct n (p a i))
      (Measure.pi fun _ : A ↦ Measure.pi fun _ : I ↦ parameterLaw n)
      (Measure.pi fun _ : A ↦ Measure.pi fun _ : I ↦ haarLaw (Fin (n+1))) :=
  measurePreserving_pi _ _ (fun _ ↦ independent_circuits_are_haar I n)

theorem continuous_circuit_mean (J : Type*) [Fintype J] (n : ℕ)
    (H : (J → U (Fin (n+1))) → ℝ) (hH : Measurable H) :
    (∫ p, H (fun j ↦ construct n (p j)) ∂Measure.pi (fun _ : J ↦ parameterLaw n)) =
      ∫ Q, H Q ∂Measure.pi (fun _ : J ↦ haarLaw (Fin (n+1))) := by
  have hh := independent_circuits_are_haar J n
  rw [← hh.map_eq,integral_map hh.measurable.aemeasurable hH.aestronglyMeasurable]

end QECC.ColumnLaw
