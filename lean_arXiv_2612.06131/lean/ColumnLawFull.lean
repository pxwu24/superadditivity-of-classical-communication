module
public import ColumnLawLayer
public import MeanLaw
public import ColumnLawBits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory MeasureTheory.Measure Matrix WithLp QECMean
open scoped Matrix QECMean

def sampleLayer (n : ℕ) (p : Signs n × Angles n) := layerMatrix p.1.1 p.1.2 p.2
theorem measurable_sampleLayer (n : ℕ) : Measurable (sampleLayer n) :=
  measurable_from_prod_countable_right fun s ↦ measurable_layer s.1 s.2

def layerLaw (n : ℕ) : Measure (U (Fin (n+1))) := ((signLaw n).prod (angleLaw n)).map (sampleLayer n)
instance layer_probability (n : ℕ) : IsProbabilityMeasure (layerLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sampleLayer n).aemeasurable).mpr inferInstance

def col (n : ℕ) (u : U (Fin (n+1))) := (u : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0
private theorem col_meas (n : ℕ) : Measurable (col n) :=
  (continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i 0).measurable

/-- Marginal equality for the literal phased, signed physical gate product,
including randomness of all the signs as a uniform finite bit string. -/
theorem layer_column_haar (n : ℕ) :
    (layerLaw n).map (col n) = (haarLaw (Fin (n+1))).map (col n) := by
  let μ := haarLaw (Fin (n+1))
  let x : EuclideanSpace ℂ (Fin (n+1)) := EuclideanSpace.single 0 1
  have hx : ‖x‖=1 := by simp [x]
  have eq (s : Signs n) : (angleLaw n).map (fun a ↦ col n (layerMatrix s.1 s.2 a)) = μ.map (col n) := by
    have ae : (fun a ↦ col n (layerMatrix s.1 s.2 a)) =ᵐ[angleLaw n]
        signedColumn n (signU ∘ s.1) (signU ∘ s.2) := by
      filter_upwards [allowed_ae n] with a ha
      exact layer_column _ _ _ ha
    rw [Measure.map_congr ae,signed_sweep_haar μ _ _ x hx]
    apply congrArg (Measure.map · μ)
    funext u
    rw [QECMean.matrixAction_coordinates]
    simp [x,col,EuclideanSpace.single]
  have hm := (col_meas n).comp (measurable_sampleLayer n)
  have hh := (MeasurePreserving.id (signLaw n)).skew_product (g:=fun s a ↦ col n (layerMatrix s.1 s.2 a))
    hm (Filter.Eventually.of_forall eq)
  rw [layerLaw, Measure.map_map (col_meas n) (measurable_sampleLayer n)]
  have hh' := congrArg (Measure.map (Prod.snd : Signs n × (Fin (n+1) → ℂ) → _)) hh.map_eq
  rw [Measure.map_map measurable_snd hh.measurable] at hh'
  exact hh'.trans Measure.snd_prod

/-- Recursively sample all levels independently. The dimension-zero unitary
group is trivial, so the first physical level is precisely its single phase. -/
def circuitLaw : (n : ℕ) → Measure (U (Fin n))
  | 0 => haarLaw (Fin 0)
  | n+1 => ((layerLaw n).prod (circuitLaw n)).map (fun p ↦ p.1 * finComplement n p.2)

theorem first_level_only_phase : circuitLaw 1 = layerLaw 0 := by
  have zeroBlock (v : U (Fin 0)) : finComplement 0 v = 1 := by
    have hv : v=1 := by apply Subtype.ext; ext i; exact Fin.elim0 i
    rw [hv,map_one]
  rw [circuitLaw]
  have f : (fun p : U (Fin 1) × U (Fin 0) ↦ p.1 * finComplement 0 p.2) = Prod.fst :=
    funext fun p ↦ by rw [zeroBlock,mul_one]
  rw [f]
  change ((layerLaw 0).prod (haarLaw (Fin 0))).map Prod.fst = _
  exact Measure.fst_prod

/-- The continuous phase/sign/beta parameter circuit of the manuscript
has exactly the normalized unitary Haar law, in every finite dimension. -/
theorem continuous_circuit_is_haar (n : ℕ) : circuitLaw n = haarLaw (Fin n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [circuitLaw,ih]
    exact fin_haar_extension (haarLaw (Fin (n+1))) (layerLaw n) (haarLaw (Fin n)) (layer_column_haar n)

end QECC.ColumnLaw
