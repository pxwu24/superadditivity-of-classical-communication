import OrderedGates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure

abbrev RotationRaw (n : ℕ) := (Fin n → Bool × Bool × ℝ) × (Fin (n+1) → ℝ)

def rotationLayerParams (n : ℕ) (u : RotationRaw n) : GateLayer n :=
  ((fun j ↦ (u.1 j).1, fun j ↦ (u.1 j).2.1), (fun j ↦ (u.1 j).2.2),u.2)

/-- Split the coordinatewise rotation triples into the two sign arrays and
fraction array and retain the separate phase array. -/
theorem grouped_layer_law (n : ℕ) (s : Measure Bool) [IsProbabilityMeasure s]
    (z : Fin n → Measure ℝ) [∀ j,IsProbabilityMeasure (z j)]
    (p : Measure (Fin (n+1) → ℝ)) [IsProbabilityMeasure p] :
    MeasurePreserving (rotationLayerParams n)
      ((Measure.pi fun j ↦ s.prod (s.prod (z j))).prod p)
      (((Measure.pi fun _ : Fin n ↦ s).prod (Measure.pi fun _ : Fin n ↦ s)).prod ((Measure.pi z).prod p)) := by
  let S := Measure.pi fun _ : Fin n ↦ s
  let Z := Measure.pi z
  have first := measurePreserving_arrowProdEquivProdArrow Bool (Bool×ℝ) (Fin n) (fun _ ↦ s) (fun i ↦ s.prod (z i))
  have second := measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin n) (fun _ ↦ s) z
  have triples := ((measurePreserving_prodAssoc S S Z).symm _).comp (((MeasurePreserving.id S).prod second).comp first)
  exact (measurePreserving_prodAssoc (S.prod S) Z p).comp (triples.prod (MeasurePreserving.id p))

/-- Regroup the printed input order (fractions, interleaved sign pairs,
phases) into the native physical parameter layout. -/
theorem printed_layer_law (n : ℕ) (s : Measure Bool) [IsProbabilityMeasure s]
    (z : Fin n → Measure ℝ) [∀ j,IsProbabilityMeasure (z j)]
    (p : Measure (Fin (n+1) → ℝ)) [IsProbabilityMeasure p] :
    MeasurePreserving
      (fun u : (Fin n → ℝ) × (Fin n → Bool×Bool) × (Fin (n+1) → ℝ) ↦
        ((fun j ↦ (u.2.1 j).1, fun j ↦ (u.2.1 j).2),u.1,u.2.2))
      ((Measure.pi z).prod ((Measure.pi fun _ : Fin n ↦ s.prod s).prod p))
      (((Measure.pi fun _ : Fin n ↦ s).prod (Measure.pi fun _ : Fin n ↦ s)).prod ((Measure.pi z).prod p)) := by
  let S := Measure.pi fun _ : Fin n ↦ s
  let Z := Measure.pi z
  have pair := measurePreserving_arrowProdEquivProdArrow Bool Bool (Fin n) (fun _ ↦ s) (fun _ ↦ s)
  have first := (MeasurePreserving.id Z).prod (pair.prod (MeasurePreserving.id p))
  have second := (measurePreserving_prodAssoc Z (S.prod S) p).symm _
  have third := (measurePreserving_swap (μ:=Z) (ν:=S.prod S)).prod (MeasurePreserving.id p)
  exact (measurePreserving_prodAssoc (S.prod S) Z p).comp (third.comp (second.comp first))

end QECC.Construction