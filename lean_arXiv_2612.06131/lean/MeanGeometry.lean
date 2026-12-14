import MeanOrbit
import MeanForm
import DetectorObjective
import ConstructionSpectrum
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

theorem weight_spectrum (w : Metric.sphere (0:WeightSpace I) 1) :
    let W := matrixOf w.val
    let h := weight_hermitian w.val
    ∑ i, h.eigenvalues i = 0 ∧ ∑ i, (h.eigenvalues i)^2 = 1 := by
  let W := matrixOf w.val
  let h := weight_hermitian w.val
  have ht : W.trace = 0 := by simp [Matrix.trace, W, matrixOf, w.val.property.2]
  have hsum := congrArg Complex.re (h.trace_eq_sum_eigenvalues)
  have h₂ : h.cfc (fun x : ℝ => id x * id x) = W * W := by rw [h.cfc_mul, h.cfc_id]
  have hh := h.trace_cfc_eq_sum_re (fun x : ℝ => id x * id x)
  rw [h₂] at hh
  have he : ((W*W).trace).re = ‖QECVerification.flatHS W‖^2 := by
    calc _ = ((Wᴴ*W).trace).re := by rw [h.eq]
         _ = ∑ j, ∑ i, ‖W i j‖^2 := Matrix.trace_conjTranspose_mul_self_re_eq_sum_norm_sq W
         _ = _ := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have wn : ‖QECVerification.flatHS W‖ = 1 := (norm_matrixOf w.val).trans (by simp)
  constructor
  · change ∑ i, h.eigenvalues i = 0
    change W.trace.re = _ at hsum
    rw [ht] at hsum
    simpa [Complex.re_sum] using hsum.symm
  · change ∑ i, (h.eigenvalues i)^2 = 1
    rw [← show ∑ i, (h.eigenvalues i)^2 = ((W*W).trace).re by simpa [pow_two] using hh.symm] at he
    simpa [wn] using he
theorem rayleigh_rows (Q : Fin 32→I→G) (w : WeightSpace I) (x : V) :
    rayleigh (testMatrix Q w) x = (∑ a, rowForm (matrixOf w) (fun i ↦ matrixAction (Q a i) x)) / 32 := by
  let innerM (A : Matrix D D ℂ) := inner ℂ x (Matrix.toEuclideanCLM (𝕜:=ℂ) A x)
  have hs (i j a) : innerM ((Q a i : Matrix D D ℂ)ᴴ * (Q a j : Matrix D D ℂ)) =
      inner ℂ (matrixAction (Q a i) x) (matrixAction (Q a j) x) := by
    simp only [innerM, matrixAction_apply, ← Matrix.star_eq_conjTranspose, map_mul, map_star,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have lin (A : Matrix D D ℂ) (c : ℂ) : innerM (c • A) = c*innerM A := by
    simp [innerM, map_smul, inner_smul_right]
  have sumI (A : I → Matrix D D ℂ) : innerM (∑ j,A j)=∑ j,innerM (A j) := by
    simp [innerM, map_sum, inner_sum]
  have sumA (A : Fin 32 → Matrix D D ℂ) : innerM (∑ j,A j)=∑ j,innerM (A j) := by
    simp [innerM, map_sum, inner_sum]
  have wt (z : ℂ) (f : Fin 32 → ℂ) :
      (z * ((32:ℂ)⁻¹ * ∑ a, f a)).re = ∑ a, (z * f a).re / 32 := by
    simp only [Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_left_comm]; norm_num [Complex.mul_re, div_eq_mul_inv, mul_comm]
  change (innerM (QECReal.weighted (QECReal.relativeAverage Q) (matrixOf w))).re = _
  simp only [QECReal.weighted, sumI, lin, QECReal.relativeAverage, Fintype.card_fin, Nat.cast_ofNat,
    ← Complex.coe_smul, sumA, hs, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.re_sum, wt, rowForm, Finset.sum_div]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end QECMean
