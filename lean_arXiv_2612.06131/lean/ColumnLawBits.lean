module
public import ColumnLawProduct
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure

abbrev Signs (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)
def signLaw (n : ℕ) : Measure (Signs n) := (PMF.uniformOfFintype (Signs n)).toMeasure
instance signLaw_probability (n : ℕ) : IsProbabilityMeasure (signLaw n) := by unfold signLaw; infer_instance

def fairSign : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure fairSign := by unfold fairSign; infer_instance

/-- Uniform sampling of the two sign arrays gives mutually independent
fair signs at every coordinate, including independence between arrays. -/
theorem signLaw_product (n : ℕ) :
    signLaw n = (Measure.pi fun _ : Fin n ↦ fairSign).prod (Measure.pi fun _ : Fin n ↦ fairSign) := by
  apply Measure.ext_of_singleton
  rintro ⟨e,d⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [show ({(e,d)} : Set (Signs n)) = {e} ×ˢ {d} by rw [Set.singleton_prod_singleton]]
  rw [Measure.prod_prod,Measure.pi_singleton,Measure.pi_singleton,Set.singleton_prod_singleton]
  simp [signLaw, fairSign, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Signs, Fintype.card_fun,ENNReal.toReal_mul,mul_inv_rev]

end QECC.ColumnLaw
