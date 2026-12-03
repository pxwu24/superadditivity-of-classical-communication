import DesignMatrices
import OrderedPhysical

/-! Exactness of the entire recursive circuit reduces to one independently
sampled phase/rotation layer per dimension. The final array then uses the
physical first-admissible rule. -/
namespace QECC.Construction
open QECMean QECC.ColumnLaw MeasureTheory
open scoped QECMean
noncomputable section

def LayerDesign (N Dg n : ℕ) (h : n≤2*N+1) : Prop :=
  ExactPlan (mapPlan (layerPlan N n h) (sampleLayer n)) (layerLaw n) matCoords Dg

private theorem multiply_embed_law (n : ℕ) (μ : Measure (U (Fin (n+1)))) (ν : Measure (U (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod (ν.map (finComplement n))).map (fun z => z.1*z.2) =
    (μ.prod ν).map (fun z => z.1*finComplement n z.2) := by
  let emb := finComplement n
  have he : MeasurePreserving emb ν (ν.map emb) := ⟨(continuous_finComplement n).measurable,rfl⟩
  have hp := (MeasurePreserving.id μ).prod he
  rw [← hp.map_eq]
  exact Measure.map_map (g := fun z : U (Fin (n+1)) × U (Fin (n+1)) => z.1*z.2)
    (continuous_fst.mul continuous_snd).measurable hp.measurable

theorem all_layers_design (N Dg n : ℕ) (hn : n≤2*N+1)
    (layer : ∀ j (hj : j≤n), LayerDesign N Dg j (hj.trans hn)) :
    ExactPlan (physicalPlan N n hn) (haarLaw (Fin (n+1))) matCoords Dg := by
  induction n with
  | zero =>
    have h0 := layer 0 le_rfl
    rw [← continuous_circuit_is_haar 1,first_level_only_phase]
    exact h0
  | succ n ih =>
    have prev := ih (by omega) (fun j hj => layer j (by omega))
    have em := embedded_design (n+1) _ _ _ prev
    have hm := product_design _ _ _ _ _ (layer (n+1) le_rfl) em
    rw [multiply_embed_law,fin_haar_extension _ _ _ (layer_column_haar (n+1))] at hm
    exact hm

#print axioms all_layers_design
end
end QECC.Construction
