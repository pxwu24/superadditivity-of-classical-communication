import PlanRegroup
import ColumnLawBits
import ColumnLawDirection
namespace QECC.Construction
open MeasureTheory MeasureTheory.Measure Set QECC.ColumnLaw
noncomputable section
def rotationPhysicalLaw (j : ℕ) : Measure (Bool×Bool×ℝ) :=
  fairSign.prod (fairSign.prod (betaFraction j))

instance (j : ℕ) : IsProbabilityMeasure (rotationPhysicalLaw j) := by unfold rotationPhysicalLaw; infer_instance

theorem rotationPhysical_interval (j : ℕ) :
    ∀ᵐ u ∂rotationPhysicalLaw j, u.2.2 ∈ Icc (0:ℝ) 1 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae
    ((beta_interval_ae j).mono fun _ h ↦ Set.Ioo_subset_Icc_self h))

theorem layer_physical_grouped (n : ℕ) :
    MeasurePreserving (rotationLayerParams n)
      ((Measure.pi fun j : Fin n ↦ rotationPhysicalLaw (n-1-j.val)).prod
        (Measure.pi fun _ : Fin (n+1) ↦ phase)) ((signLaw n).prod (angleLaw n)) := by
  rw [signLaw_product,angleLaw_product]
  exact grouped_layer_law n fairSign (fractionAt n) _

#print axioms layer_physical_grouped
end
end QECC.Construction