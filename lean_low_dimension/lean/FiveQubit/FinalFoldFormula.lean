import FiveQubit.FinalFold

/-! Matrix identities for the five-qubit input in the coordinate system of the Letter. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates

/-- Projector onto the first twenty-five levels of the physical input. -/
def Q := embed * embedᴴ

theorem Q_adjoint : Qᴴ = Q := by
  simp only [Q,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem Q_sq : Q * Q = Q := by
  rw [Q,Matrix.mul_assoc, ← Matrix.mul_assoc embedᴴ, embed_isometry, Matrix.one_mul]

theorem op_Q (p : Env) : op (p,false) * Q = op (p,false) := by
  rw [op_label,Q, Matrix.mul_assoc, ← Matrix.mul_assoc embedᴴ,embed_isometry,Matrix.one_mul]

theorem low_completeness : ∑ p, (op (p,false))ᴴ * op (p,false) = Q := by
  have h (p : Env) : (op (p,false))ᴴ * op (p,false) =
      embed * ((K p)ᴴ * K p) * embedᴴ := by
    simp only [op_label,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum,kraus_complete,Matrix.mul_one,Q]

theorem high_completeness : ∑ p, (op (p,true))ᴴ * op (p,true) = 1 - Q := by
  have h := op_complete
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool,low_completeness] at h
  exact eq_sub_of_add_eq h

/-- In the 32-level register, the fold is exactly QρQ + RρR†. -/
theorem fold_mat (ρ : State Five) :
    embed * (fold ρ).mat * embedᴴ = Q * ρ.mat * Q + R * ρ.mat * Rᴴ := by
  simp only [fold,applyK,Fintype.sum_bool,accepts,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Q,R,Matrix.conjTranspose_mul,Matrix.mul_assoc,add_comm]

/-- Single-use matrix formula in the Letter, before splitting its two branches. -/
theorem channel_mat (ρ : State Five) :
    (phi ρ).mat =
    ∑ p, op (p,false) * (ρ.mat + R * ρ.mat * Rᴴ) * (op (p,false))ᴴ := by
  rw [physical_one, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_bool, op_high, Matrix.mul_add, Matrix.add_mul, add_comm]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem range_one : Set.range phi = Set.range active := range_surj active fold fold_onto

theorem range_two : Set.range phi₂ = Set.range paired := range_surj paired fold₂ fold₂_onto

end FiveQubit.Fold
