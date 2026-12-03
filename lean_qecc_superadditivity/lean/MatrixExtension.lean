import Extension
import OneCoherent.Concavity
import QICLean.Analysis.CfcConjugation
import Mathlib.Tactic.Linarith

/-! Specialization of the flagged-ensemble Holevo identity to density
matrices with the eigenvalue-defined von Neumann entropy. -/
namespace QECShor.MatrixExtension
open QECShor Matrix Real
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev State (N : ℕ) := {A : Mat N // A.PosSemidef ∧ A.trace = 1}
def S {N : ℕ} (a : State N) := vonNeumannEntropy a.val a.property.1.isHermitian

def mixState {N : ℕ} : Mix (State N) := fun {_} _ w A =>
  ⟨OneCoherent.averageMatrix w.p (fun i => (A i).val),
   OneCoherent.averageMatrix_posSemidef _ _ w.nonneg (fun i => (A i).property.1),
   OneCoherent.averageMatrix_trace_one _ _ w.total (fun i => (A i).property.2)⟩

def rotate {N : ℕ} (U : unitary (Mat N)) (a : State N) : State N :=
  ⟨(U : Mat N) * a.val * (U : Mat N)ᴴ,
    a.property.1.mul_mul_conjTranspose_same _,
    by rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
           Matrix.one_mul, a.property.2]⟩

theorem rotate_entropy {N : ℕ} (U : unitary (Mat N)) (a : State N) :
    S (rotate U a) = S a := by
  have h : (U : Mat N)ᴴ * ((U : Mat N) * a.val) = a.val := by
    rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
        Matrix.one_mul]
  have he := vonNeumannEntropy_mul_comm ((U : Mat N) * a.val) (U : Mat N)ᴴ
    (rotate U a).property.1.isHermitian (h.symm ▸ a.property.1.isHermitian)
  exact he.trans (vonNeumannEntropy_congr h _ _)

def mixedMat (N : ℕ) := Matrix.diagonal (fun _ : Fin N => (((N : ℝ)⁻¹ : ℝ) : ℂ))

theorem mixed_entropy {N : ℕ} (hN : 0 < N) (a : State N) (ha : a.val = mixedMat N) :
    S a = Real.log N := by
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have htr := a.property.1.isHermitian.trace_cfc_eq_sum_re Real.negMulLog
  rw [RCLike.re_eq_complex_re, ← Matrix.IsHermitian.cfc_eq] at htr
  change ∑ i, Real.negMulLog (a.property.1.isHermitian.eigenvalues i) = _
  rw [← htr]
  rw [ha, mixedMat, Matrix.cfc_diagonal (fun _ : Fin N => (N:ℝ)⁻¹) Real.negMulLog
    Real.continuous_negMulLog.continuousOn, Matrix.trace_diagonal]
  simp [Real.negMulLog, hpos, ← mul_assoc, Complex.log_re]

/-- The twirl hypothesis is now a matrix identity on all density
matrices, exactly the trace-one specialization needed for this lemma. -/
theorem extension_chi_matrix {X Z : Type} [Nonempty X] [Fintype Z] [Nonempty Z] [DecidableEq Z]
    {N : ℕ} (hN : 0 < N) (F : X → State N) (U : Z → unitary (Mat N))
    (htwirl : ∀ a : State N,
      (mixState (uniform Z) (fun z => rotate (U z) a)).val = mixedMat N) :
    chi S (@mixState N) (extension (@mixState N) (fun z => rotate (U z)) F) =
      Real.log N - sInf (Set.range (S ∘ F)) := by
  apply extension_chi
  · exact fun a => vonNeumannEntropy_nonneg_of_posSemidef_trace_one a.property.1 a.property.2
  · exact fun a => vonNeumannEntropy_le_log_dim a.property hN
  · intro ι _ w y
    exact OneCoherent.entropy_concave_fin _ _ w.nonneg w.total (fun i => (y i).property.1)
      (fun i => (y i).property.2)
  · intro z y
    apply Subtype.ext
    change ∑ j, (if j = z then (1 : ℝ) else 0) • (y j).val = (y z).val
    simp [ite_smul]
  · exact fun z y => rotate_entropy (U z) y
  · exact fun y => mixed_entropy hN _ (htwirl y)

#print axioms extension_chi_matrix
end
end QECShor.MatrixExtension
