import MeanComparison
import MeanGeometry
import DetectorObjective
import MeanScaled
import QICLean.Analysis.Entropy

/-! Haar moment of the actual weighted compression for every fixed pair of
unit-sphere test vectors in the displayed objective. -/
open Real MeasureTheory ProbabilityTheory Finset Matrix WithLp QECDetector
open scoped Matrix InnerProductSpace BigOperators
noncomputable section
namespace QECMean
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => EuclideanSpace ℂ D
local notation "G" => unitary (Matrix D D ℂ)
local notation "m" => Fintype.card D

theorem haar_row_signed [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : Metric.sphere (0:V) 1) (w : Metric.sphere (0:WeightSpace I) 1)
    (hm : 1<m) (σ : ℝ) (hs : |σ| ≤ 1) :
    (∫ q : I→G, exp (σ*(2/9)*((m:ℝ)-1) * rowForm (matrixOf w.val) (fun i ↦ matrixAction (q i) x.val))
      ∂Measure.pi fun _ : I ↦ μ) ≤ exp ((m:ℝ) * (-log (1-2/9) - 2/9)) := by
  let a := (∫ r : V, ‖r‖ ∂standardLaw D)^2
  have hra : (m:ℝ)-1 ≤ a := raw_radius_lower D
  have hmR : 1 < (m:ℝ) := by exact_mod_cast hm
  have ha : 0<a := by linarith
  let r := σ * (((m:ℝ)-1)/a)
  have habs : |r| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmR.le) ha.le)]
    exact mul_le_one₀ hs (div_nonneg (sub_nonneg.mpr hmR.le) ha.le) ((div_le_one ha).mpr hra)
  let W := matrixOf w.val
  let hW := weight_hermitian w.val
  obtain ⟨htr,h₂⟩ := weight_spectrum w
  let s := (2/9:ℝ)*r
  obtain ⟨hspec,detBound⟩ := scaled_determinant hW.eigenvalues htr h₂ r habs
  have bound := haar_row_mgf μ x.val (by simpa using x.property) hW w.val.property.2 s hspec
  have coeff : s*a=σ*(2/9)*((m:ℝ)-1) := by dsimp [s,r]; field_simp <;> ring
  change (∫ q : I→G, exp (s*a*rowForm W (fun i ↦ matrixAction (q i) x.val)) ∂Measure.pi fun _ : I ↦ μ) ≤ _ at bound
  rw [coeff] at bound
  rw [Real.exp_nat_mul]
  exact bound.trans (pow_le_pow_left₀ (prod_nonneg fun i _ ↦ (inv_pos.mpr (sub_pos.mpr (hspec i))).le) detBound _)

#print axioms haar_row_signed
end QECMean
