import RealAverage
import RealCircuit
import RealSquare
import Mathlib.LinearAlgebra.UnitaryGroup

open Matrix Finset QECVerification QECPaper QECNumbers
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECReal

variable {α I : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype I] [DecidableEq I] [Nonempty I]

abbrev ErrorIndex := Fin (2 ^ 17)
abbrev nReg (α I : Type*) [Fintype α] [Fintype I] := Fintype.card (α × (I ⊕ I))
abbrev dReg (I : Type*) [Fintype I] := Fintype.card (I ⊕ I)

def circuitEncoder (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    Matrix (Fin (nReg α I)) (Fin (dReg I)) ℂ :=
  (encoder F).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

def circuitUnitary (Q : α → ErrorIndex → unitary (Matrix I I ℂ))
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1) (i : ErrorIndex) :
    unitary (Physical (nReg α I)) :=
  let e := (Fintype.equivFin (α × (I ⊕ I))).symm
  ⟨(physicalError Q 0 i F).submatrix e e, Matrix.mem_unitaryGroup_iff'.2 (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      physical_error_isometry _ _ _ _ hF, Matrix.submatrix_one_equiv])⟩

theorem circuitEncoder_isometry (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1) :
    (circuitEncoder F)ᴴ * circuitEncoder F = 1 := by
  have h : (encoder F)ᴴ * encoder F = 1 := by
    rw [encoder, controlled_stack]
    simp only [Matrix.mul_one, stack_gram, hF]
    simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_ne_zero]
  simp [circuitEncoder, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one_equiv]

private theorem circuitEncoder_real (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (realF : ∀ a, (F a).map (starRingEnd ℂ) = F a) :
    (circuitEncoder F).map (starRingEnd ℂ) = circuitEncoder F := by
  have he : (encoder F).map (starRingEnd ℂ) = encoder F := by
    rw [encoder, controlled_stack]
    simp only [Matrix.mul_one]
    ext ⟨a,i⟩ j
    have h : starRingEnd ℂ (F a i j) = F a i j :=
      congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ => M i j) (realF a)
    simp [stack, Matrix.map_apply, h]
  exact congrArg (fun M : Matrix (α × (I ⊕ I)) (I ⊕ I) ℂ =>
    M.submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm) he

private theorem circuitError_real (Q : α → ErrorIndex → unitary (Matrix I I ℂ)) (i : ErrorIndex)
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (realF : ∀ a, (F a).map (starRingEnd ℂ) = F a) :
    (physicalError Q 0 i F).map (starRingEnd ℂ) = physicalError Q 0 i F := by
  ext ⟨a,p⟩ ⟨b,q⟩
  by_cases h : a = b
  · subst b
    have hh (M : Matrix I I ℂ) :
        (realify M * F a).map (starRingEnd ℂ) = realify M * F a := by
      rw [Matrix.map_mul, realify_real, realF]
    simpa [physicalError, controlled, Matrix.map_apply] using
      congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ => M p q)
        (hh ((Q a 0 : Matrix I I ℂ)ᴴ * (Q a i : Matrix I I ℂ)))
  · simp [physicalError, controlled, h, Matrix.map_apply]

def circuitGap (Q : α → ErrorIndex → unitary (Matrix I I ℂ)) (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (hF : ∀ a, (F a)ᴴ * F a = 1) : ℝ :=
  let U := circuitUnitary Q F hF
  let J := circuitEncoder F
  2 * projectedMinimum U J (circuitEncoder_isometry F hF) -
    squareMinimum (fun i => (U i : Physical (nReg α I))) (J * Jᴴ)

theorem circuit_realities (Q : α → ErrorIndex → unitary (Matrix I I ℂ))
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1)
    (realF : ∀ a, (F a).map (starRingEnd ℂ) = F a) :
    (∀ i, ((circuitUnitary Q F hF i : Physical (nReg α I))).map star = circuitUnitary Q F hF i) ∧
    ((circuitEncoder F * (circuitEncoder F)ᴴ).map star = circuitEncoder F * (circuitEncoder F)ᴴ) := by
  let U := circuitUnitary Q F hF
  let J := circuitEncoder F
  have hu (i) : ((U i : Physical (nReg α I))).map star = U i := by
    ext p q
    simpa [U, circuitUnitary, Matrix.map_apply, Matrix.submatrix_apply] using
      congrArg (fun M : Matrix (α × (I ⊕ I)) (α × (I ⊕ I)) ℂ =>
        M ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q)) (circuitError_real Q i F realF)
  have hj : (J * Jᴴ).map star = J * Jᴴ := by
    change (J * Jᴴ).map (starRingEnd ℂ) = _
    have hs : Jᴴ.map (starRingEnd ℂ) = Jᴴ := by
      ext i j
      simpa [J, Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def] using
        congrArg (starRingEnd ℂ) (congrArg (fun M : Matrix (Fin (nReg α I)) (Fin (dReg I)) ℂ => M j i)
          (circuitEncoder_real F realF))
    rw [Matrix.map_mul, hs, show J.map (starRingEnd ℂ) = J from circuitEncoder_real F realF]
  exact ⟨hu,hj⟩

theorem circuit_gap_bound (Q : α → ErrorIndex → unitary (Matrix I I ℂ))
    (F : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (hF : ∀ a, (F a)ᴴ * F a = 1)
    (invol : ∀ a, F a * F a = 1) (realF : ∀ a, (F a).map (starRingEnd ℂ) = F a)
    (hn : nReg α I = 2^50) (hd : dReg I = 2^45)
    (bound : sSup (Set.range (fun W : {W : Matrix ErrorIndex ErrorIndex ℂ // admissible W} =>
      ‖weighted (relativeAverage Q) W.val‖)) ≤ 0.433) :
    gapBound ≤ circuitGap Q F hF ∧ 4/10^8 < circuitGap Q F hF := by
  let U := circuitUnitary Q F hF
  let J := circuitEncoder F
  obtain ⟨hu,hj⟩ := circuit_realities Q F hF realF
  refine fifty_qubit_real_square U J (circuitEncoder_isometry F hF) hn hd hu hj ?_
  have he (i : ErrorIndex) : (U i : Physical (nReg α I)) * J = finiteError Q 0 i := by
    simp [U, J, circuitUnitary, circuitEncoder, Matrix.submatrix_mul_equiv, physical_error_on_code,
      invol, finiteError]
  simpa only [codeDefect, he, defect_of_relative_average] using bound

#print axioms circuit_gap_bound
end QECReal
