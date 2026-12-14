import DetectorObjective
import Mathlib.Analysis.Normed.Operator.NNNorm

open Matrix Finset Set Metric MeasureTheory WithLp
open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QECDetector
variable {α κ D : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [Fintype D] [DecidableEq D]

def testMap (Q : α → κ → unitary (Matrix D D ℂ)) : WeightSpace κ →L[ℝ] Matrix D D ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := testMatrix Q
    map_add' := by
      intro v w
      simp [testMatrix, QECReal.weighted, matrixOf, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r w
      ext i j
      simp [testMatrix, QECReal.weighted, matrixOf, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul, Finset.mul_sum, mul_assoc] }

theorem testMatrix_hermitian (Q : α → κ → unitary (Matrix D D ℂ)) (w : WeightSpace κ) :
    (testMatrix Q w).IsHermitian := by
  have ha (i j : κ) : (QECReal.relativeAverage Q i j)ᴴ = QECReal.relativeAverage Q j i := by
    simp [QECReal.relativeAverage, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul]
  unfold Matrix.IsHermitian testMatrix QECReal.weighted
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, ha]
  rw [Finset.sum_comm]
  simp only [matrixOf, w.property.1]

theorem traceEnergy_controls (Q : α → κ → unitary (Matrix D D ℂ))
    (w : sphere (0:WeightSpace κ) 1) :
    ‖(testMatrix Q w.val).trace‖^2 ≤ traceEnergy Q := by
  let t : κ × κ → ℂ := fun p =>
    if p.1 = p.2 then 0 else (QECReal.relativeAverage Q p.1 p.2).trace
  have innerEq : (testMatrix Q w.val).trace = ∑ p : κ × κ, w.val.val p * t p := by
    simp only [testMatrix, QECReal.weighted, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i=j
    · subst j; simp [t, matrixOf, w.val.property.2]
    · simp [t, matrixOf, h]
  have energy : ∑ p, ‖t p‖^2 = traceEnergy Q := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add univ _ (mem_univ i)]
    simp only [t, if_pos rfl, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    apply sum_congr rfl
    intro j hj
    simp [Ne.symm (ne_of_mem_erase hj)]
  have u : (∑ p, ‖w.val.val p‖^2) = 1 := by
    have hn : ‖w.val.val‖ = 1 := by exact mem_sphere_zero_iff_norm.mp w.property
    exact (EuclideanSpace.norm_sq_eq w.val.val).symm.trans (by rw [hn, one_pow])
  rw [innerEq]
  calc _ ≤ (∑ p : κ × κ, ‖w.val.val p‖ * ‖t p‖)^2 := by
         apply (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
         simpa only [norm_mul] using norm_sum_le univ (fun p : κ × κ => w.val.val p * t p)
       _ ≤ _ := by simpa only [energy, u, one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq univ (fun p => ‖w.val.val p‖) (fun p => ‖t p‖)

theorem objective_trace_lt_one (Q : α → κ → unitary (Matrix D D ℂ)) (h : objective Q < 1) :
    10^6/(Fintype.card D:ℝ)^2 * traceEnergy Q < 1 := by
  have pos := mul_nonneg
    (a := (1000 * 3^(Fintype.card D-1) * 1001^(Fintype.card κ ^2) /
      testPoly (Fintype.card D) 0.287 : ℝ)) (div_nonneg (by positivity) (testPoly_pos _ _).le)
    (angularMoment_nonneg Q)
  unfold objective at h
  linarith

end QECDetector
