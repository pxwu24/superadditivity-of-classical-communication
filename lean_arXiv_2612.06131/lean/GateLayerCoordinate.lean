import GateLayerTest
import GateLocalMeasures

import GatePhysicalDistribution
import Mathlib.Tactic

noncomputable section
namespace QECC.Construction
open Matrix MeasureTheory QECC.ColumnLaw MvPolynomial Real Set
open Function (update)
open scoped QECMean

theorem phase_coordinate_exact (N n : ℕ) (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ)
    (hP : p.totalDegree < 2*N+1) (r : Fin n → RotationParam) (θ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (∫ t, packedTest p (r,update θ i t) ∂planLaw (phasePlan N)) =
      ∫ t, packedTest p (r,update θ i t) ∂phase := by
  obtain ⟨q,hq,h⟩ := packed_phase_poly p r θ i
  simp_rw [← h]
  rw [integral_phasePlan]
  exact phase_exact_poly q (hq.trans_lt hP)

theorem rotation_coordinate_exact (N n j D : ℕ) (hj : j<2*N+1)
    (p : MvPolynomial (MatrixVar (Fin (n+1))) ℂ) (hP : p.totalDegree ≤ D) (budget : D/2+j<2*N+1)
    (r : Fin n → RotationParam) (θ : Fin (n+1) → ℝ) (i : Fin n)
    (support : ∀ᵐ z ∂planLaw (betaPlan N j hj), z ∈ Icc (0:ℝ) 1) :
    (∫ t, packedTest p (update r i t,θ) ∂fairSign.prod (fairSign.prod (planLaw (betaPlan N j hj)))) =
      ∫ t, packedTest p (update r i t,θ) ∂rotationPhysicalLaw j := by
  let f (t : RotationParam) := packedTest p (update r i t,θ)
  have insert : Measurable (fun t : RotationParam => (update r i t, θ)) :=
    ((measurable_update' (X:=fun _ : Fin n => RotationParam) (a:=i)).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_const
  have phi : Measurable f := (packedTest_meas p).comp insert
  obtain ⟨B,bd⟩ := packedTest_bounded p
  have bf (x) : ‖f x‖ ≤ B := bd _
  obtain ⟨q,hq,h⟩ := packed_rotation_poly p r θ i
  change ∀ x, eval (signedValues (signedC x) (signedS x)) q = f x at h
  let F (u v : ℝ) := eval (signedValues u v) q
  have signEq (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : signsAt f z = fourSigns F z := by
    unfold signsAt fourSigns
    simp only [← h]
    simp [F,signedC,signedS,signR,safeFraction_eq hz]
  have disc := integral_congr_ae (support.mono signEq)
  have cont := integral_congr_ae ((beta_interval_ae j).mono (fun z hz => signEq z (Ioo_subset_Icc_self hz)))
  change (∫ t, f t ∂fairSign.prod (fairSign.prod (planLaw (betaPlan N j hj)))) =
    ∫ t, f t ∂fairSign.prod (fairSign.prod (betaFraction j))
  rw [rotated_integral _ _ phi bf,rotated_integral _ _ phi bf,disc,cont,integral_betaPlan]
  exact rotation_exact_poly rfl j q (hq.trans hP) budget

end QECC.Construction
