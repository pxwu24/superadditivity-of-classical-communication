import GateLayerMoments
import GateLayerDistribution

noncomputable section
namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure MvPolynomial QECC.ColumnLaw
open scoped QECMean

theorem safeParams_of_allowed {n : ℕ} (t : PackedLayer n) (h : allowed (rotationLayerParams n t).2) :
    safeParams t = rotationLayerParams n t := by
  have frac : (fun i => safeFraction (t.1 i).2.2) = fun i => (t.1 i).2.2 :=
    funext fun i => safeFraction_eq (h i)
  simp only [safeParams,rotationLayerParams,frac]

theorem exact_layer (N n D : ℕ) (hn : n≤2*N+1) (hD : D<2*N+1) (budget : D/2+n<2*N+1) :
    ExactPlan (mapPlan (layerPlan N n hn) (sampleLayer n)) (layerLaw n) matCoords D := by
  intro p hp
  let g (s : GateLayer n) := eval (matCoords (sampleLayer n s)) p
  have mg : Measurable g := (continuous_mat_test p).measurable.comp (measurable_sampleLayer n)
  have hd := layer_plan_grouped N n hn
  have hc := layer_physical_grouped n
  have okd := hd.quasiMeasurePreserving.ae ((ae_plan_iff (layerPlan N n hn) (fun s => allowed s.2)).mpr
    (fun d i => layer_node_interval N n hn d i))
  have native : ∀ᵐ s ∂(signLaw n).prod (angleLaw n), allowed s.2 :=
    quasiMeasurePreserving_snd.ae (allowed_ae n)
  have okc := hc.quasiMeasurePreserving.ae native
  have hd' := hd.hasLaw.integral_comp mg.aestronglyMeasurable
  have hc' := hc.hasLaw.integral_comp mg.aestronglyMeasurable
  have tr (t : PackedLayer n) (h : allowed (rotationLayerParams n t).2) :
      g (rotationLayerParams n t) = packedTest p t := by simp only [packedTest,safeParams_of_allowed t h,g]
  change planAvg (layerPlan N n hn) g = _
  rw [← integral_plan, ← hd', layerLaw, integral_map (measurable_sampleLayer n).aemeasurable
    (continuous_mat_test p).aestronglyMeasurable]
  change _ = ∫ s, g s ∂(signLaw n).prod (angleLaw n)
  rw [← hc']
  exact (integral_congr_ae (okd.mono tr)).trans ((packed_layer_moments N n D hn hD budget p hp).trans
    (integral_congr_ae (okc.mono tr)).symm)

#print axioms exact_layer
end QECC.Construction
