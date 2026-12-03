import MeanGaussian
import DetectorObjective

open Matrix Finset Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECDetector
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]

theorem norm_eigen_attained {A : Matrix D D ℂ} (h : A.IsHermitian) :
    ∃ i, |h.eigenvalues i| = ‖A‖ := by
  let g : D → ℂ := Complex.ofReal ∘ h.eigenvalues
  have hh : ‖A‖ = ‖g‖ := by
    conv_lhs => rw [h.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => ‖g j‖) univ_nonempty
  have hg : ‖g‖ ≤ ‖g i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun j => hi j (mem_univ j))
  have hi' : ‖g i‖ = ‖g‖ := le_antisymm (norm_le_pi_norm g i) hg
  exact ⟨i,by simpa [g, hh, Real.norm_eq_abs] using hi'⟩

theorem abs_trace_eigen {A : Matrix D D ℂ} (h : A.IsHermitian) :
    |∑ i, h.eigenvalues i| = ‖A.trace‖ := by
  rw [h.trace_eq_sum_eigenvalues]
  calc _ = ‖((∑ i, h.eigenvalues i : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
       _ = _ := congrArg norm (Complex.ofReal_sum _ _)

end QECDetector
