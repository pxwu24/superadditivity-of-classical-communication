import FiveQubit.FinalFold
import FiveQubit.Twirl

/-! Explicit 25-element displacement orbit for the active 25-to-30 channel. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates
open scoped Kronecker

def Y (u : Site) := (1 : Matrix Gates.Flag Gates.Flag ℂ) ⊗ₖ Twirl.P u

theorem Y_unitary (u : Site) : (Y u)ᴴ * Y u = 1 := by
  rw [Y,conjTranspose_kronecker, ← mul_kronecker_mul, Twirl.P_unitary,
    Matrix.conjTranspose_one,Matrix.one_mul,one_kronecker_one]

theorem Y_entry (u : Site) (A : Matrix Output Output ℂ) (t s : Gates.Flag) (b c : F) :
    (Y u * A * (Y u)ᴴ) (t,b) (s,c) =
    (Twirl.P u * A.submatrix (fun i => (t,i)) (fun i => (s,i)) * (Twirl.P u)ᴴ) b c := by
  simp only [Y,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,apply_ite star,star_zero,
    mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,ite_true,
    Matrix.submatrix_apply]

theorem apply_active (ρ : State Site) : (applyK K kraus_complete ρ).mat =
    (State.flagged (single ρ)).mat := (active_eq ρ).symm

theorem covariance (ρ : State Site) (u : Site) :
    (applyK K kraus_complete (ρ.encode (Twirl.R u) (Twirl.R_unitary u))).mat =
    Y u * (applyK K kraus_complete ρ).mat * (Y u)ᴴ := by
  rw [apply_active,apply_active]
  change (State.flagged (single (Twirl.displaced ρ u))).mat = _
  ext ⟨t,b⟩ ⟨s,c⟩
  rw [Y_entry,State.flagged_apply,Twirl.single_cov]
  by_cases h : t=s
  · subst s
    have he : (State.flagged (single ρ)).mat.submatrix (fun i => (t,i)) (fun i => (t,i)) =
        (Fintype.card Gates.Flag : ℝ)⁻¹ • (single ρ t).mat := by
      ext i j
      simp only [Matrix.submatrix_apply, State.flagged_apply,ite_true,Matrix.smul_apply]
    rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,ite_eq_left rfl]
  · have he : (State.flagged (single ρ)).mat.submatrix (fun i => (t,i)) (fun i => (s,i)) = 0 := by
      ext i j
      simp [State.flagged_apply,h]
    simp [he,h]

theorem twirl (ρ : State Site) :
    ∑ u : Site, (Fintype.card Site : ℝ)⁻¹ •
      (applyK K kraus_complete (ρ.encode (Twirl.R u) (Twirl.R_unitary u))).mat =
    (State.mixed Output).mat := by
  let σ := ρ.encode embed embed_isometry
  have he (u : Site) : (applyK K kraus_complete (ρ.encode (Twirl.R u) (Twirl.R_unitary u))).mat =
      (FiveQubit.phi (Twirl.msg σ u)).mat := by
    have hr : restrict32 σ = ρ := State.ext (reset_encode ρ.mat)
    have ht : restrict32 (Twirl.msg σ u) = Twirl.displaced (restrict32 σ) u :=
      State.ext (reset_encode _)
    rw [apply_active,FiveQubit.phi,one,ht,hr]
    rfl
  simp only [he]
  exact congrArg State.mat (Twirl.average_msg σ)

end FiveQubit.Fold
