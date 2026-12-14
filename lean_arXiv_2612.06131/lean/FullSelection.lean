import CircuitDesign
import PlanArray
import ObjectivePolynomial
import RandomChannel

/-! The actual printed array, selected from its finite gate lists, is
certified as soon as the one-layer gate cubature is supplied at every
dimension. No mean, defect or optimized entropy gap is assumed here. -/
namespace QECC.Construction
open QECC.ColumnLaw QECDetector QECReal QECMean MeasureTheory MvPolynomial
open scoped QECMean
noncomputable section

def meanFor {X : Type} (p : Plan X) (f : X → ℝ) := listMean p.lists (f ∘ p.read)

private theorem real_mean {X : Type} [MeasurableSpace X] (p : Plan X) (μ : Measure X) (f : X → ℝ)
    (h : planAvg p (fun x => (f x:ℂ)) = ∫ x, (f x:ℂ) ∂μ) :
    meanFor p f = ∫ x, f x ∂μ := by
  rw [real_average,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private theorem selected_grid (p : Plan IndexedQ) (h : meanFor p objective<1) :
    successful (chosen (mapPlan p (fun q a => q (orderedControls a))) objective) := by
  apply successful_of_objective
  apply (chosen_le_average _ _).trans_lt
  change (∑ u, leafWeight p.lists u * objective (fun a => p.read u (orderedControls a))) < 1
  simp_rw [objective_reindex orderedControls]
  simpa only [meanFor,listMean_eq_sum,Function.comp_def] using h

private theorem reindex_mean (p : Plan IndexedQ) :
    meanFor (mapPlan p (fun q a => q (orderedControls a))) objective = meanFor p objective := by
  apply congrArg (listMean p.lists)
  funext u
  exact objective_reindex orderedControls _

def indexedGrid : Plan IndexedQ :=
  let p : Plan (U HalfData) := physicalPlan fejerIndex topLevel printed_support
  let row := tabPlan (2^17) (fun _ => p)
  tabPlan 32 (fun _ => row)

theorem indexed_mean_of_layer_design
    (layer : ∀ j (hj : j≤topLevel), LayerDesign fejerIndex (64*2^44) j (hj.trans printed_support)) :
    meanFor indexedGrid objective =
      ∫ q : IndexedQ, objective q ∂jointLaw (haarLaw HalfData) := by
  let p : Plan (U HalfData) := physicalPlan fejerIndex topLevel printed_support
  letI : BorelSpace (U HalfData) := @Subtype.borelSpace (Matrix HalfData HalfData ℂ) _
    (QECMean.matrixMeasurable HalfData) (QECMean.matrixBorel HalfData) _
  let Dg := 64*2^44
  let μ := haarLaw HalfData
  have single : ExactPlan p μ matCoords Dg := all_layers_design _ _ _ printed_support layer
  have cc := continuous_mat_coord (D := HalfData)
  let row := tabPlan (2^17) (fun _ => p)
  let grid := tabPlan 32 (fun _ => row)
  have hr := independent_plan_design p μ matCoords cc Dg single (2^17)
  have hc (s : Fin (2^17) × MatrixVar HalfData) :
      Continuous (fun y : Fin (2^17) → U HalfData => arrayCoordinates matCoords (2^17) y s) :=
    (cc s.2).comp (continuous_apply s.1)
  have arr := independent_plan_design row _ (arrayCoordinates matCoords (2^17)) hc Dg hr 32
  obtain ⟨poly,hd,ev⟩ := actual_objective_polynomial (A:=Fin 32) (I:=ErrorIndex) (D:=HalfData)
  have hg : poly.totalDegree ≤ Dg := by simpa [Dg,HalfData] using hd
  have test (q : IndexedQ) : eval (arrayCoordinates (arrayCoordinates matCoords (2^17)) 32 q) poly = (objective q : ℂ) := by
    rw [← ev]
    apply congrArg (fun z : EntryVar (Fin 32) ErrorIndex HalfData → ℂ => eval z poly)
    funext ⟨a,i,u,v,b⟩
    cases b <;> simp [arrayCoordinates,entries,matCoords,mark]
  have he := arr poly hg
  change planAvg grid (fun q => eval (arrayCoordinates (arrayCoordinates matCoords (2^17)) 32 q) poly) =
    ∫ q : IndexedQ, eval (arrayCoordinates (arrayCoordinates matCoords (2^17)) 32 q) poly ∂jointLaw μ at he
  simp_rw [test] at he
  exact real_mean grid (jointLaw μ) objective he

theorem printed_mean_of_layer_design
    (layer : ∀ j (hj : j≤topLevel), LayerDesign fejerIndex (64*2^44) j (hj.trans printed_support)) :
    meanFor printedPhysical objective =
      ∫ q : IndexedQ, objective q ∂jointLaw (haarLaw HalfData) :=
  (reindex_mean indexedGrid).trans (indexed_mean_of_layer_design layer)

theorem chosen_physical_of_layer_design
    (layer : ∀ j (hj : j≤topLevel), LayerDesign fejerIndex (64*2^44) j (hj.trans printed_support)) :
    successful chosenArray := by
  have hm : (∫ q : IndexedQ,objective q ∂jointLaw (haarLaw HalfData)) < 2/(10:ℝ)^12 :=
    haar_mean (Fintype.card_fin _) (Fintype.card_fin _)
  exact selected_grid indexedGrid ((indexed_mean_of_layer_design layer).trans_lt (hm.trans (by norm_num)))

#print axioms chosen_physical_of_layer_design
end
end QECC.Construction
