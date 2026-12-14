import FiveQubit.FinalPurityGram
import FiveQubit.FinalPurityCode

/-! Explicit eigenvalue multiplicities for the 150-by-150 error Gram matrix. -/
noncomputable section
namespace FiveQubit.FinalPurity
open Gates Code Matrix Finset
open scoped ComplexOrder

private theorem roots_blocks {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    (s : T → State I) (a : ℂ) :
    (blockDiagonal fun t => a • (s t).mat).charpoly.roots =
      (univ : Finset (I × T)).val.map (fun p => a * ((s p.2).eig p.1 : ℂ)) := by
  let U : T → Matrix I I ℂ := fun t => (s t).psd.isHermitian.eigenvectorUnitary
  let d (t : T) (i : I) := a * ((s t).eig i : ℂ)
  have hu (t : T) : (U t)ᴴ * U t = 1 :=
    ((s t).psd.isHermitian.eigenvectorUnitary).property.1
  have e (t : T) : a • (s t).mat = U t * diagonal (d t) * (U t)ᴴ := by
    have h : (s t).mat = U t * diagonal (fun i => ((s t).eig i : ℂ)) * (U t)ᴴ := by
      conv_lhs => rw [(s t).psd.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    rw [h, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hd : a • diagonal (fun i => ((s t).eig i : ℂ)) = diagonal (d t) := by
      ext i j
      by_cases h : i=j <;> simp [h,d]
    rw [hd]
  have hU : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  have hb : (blockDiagonal fun t => a • (s t).mat) =
      blockDiagonal U * diagonal (fun p : I × T => d p.2 p.1) * (blockDiagonal U)ᴴ := by
    rw [← blockDiagonal_diagonal d, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    simp only [e]
  rw [hb, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal,
    Polynomial.roots_prod]
  · simp [-map_mul,d]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

def spectralOrder : (F × Gates.Flag × F) ≃ Physical where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem noisy_blocks (ρ : State Site) :
    (noisy ρ).submatrix spectralOrder spectralOrder =
    blockDiagonal (fun p : Gates.Flag × F => (30:ℂ)⁻¹ • (single ρ p.1).mat) := by
  ext ⟨b,t,e⟩ ⟨c,s,f⟩
  rw [code_output]
  change (flaggedCode ρ).mat ((t,e),b) ((s,f),c) = _
  rw [flaggedCode, State.flagged_apply, blockDiagonal_apply']
  simp [Fintype.card_prod, ZMod.card, Complex.real_smul]

/-- For each flag the five eigenvalues are divided by 30 and repeated
once for each of the five environment labels. Zeros are included. -/
theorem gram_spectrum (x : Input) :
    (gram x).charpoly.roots = (univ : Finset (F × Gates.Flag × F)).val.map
      (fun p => (30:ℂ)⁻¹ * ((single (state x) p.2.1).eig p.1 : ℂ)) := by
  have e : (gram x).charpoly =
      (blockDiagonal (fun p : Gates.Flag × F =>
      (30:ℂ)⁻¹ • (single (state x) p.1).mat)).charpoly := by
    refine (gram_charpoly x).trans ?_
    exact (Matrix.charpoly_reindex spectralOrder.symm (noisy (state x))).symm.trans
      (congrArg Matrix.charpoly (noisy_blocks (state x)))
  exact (congrArg Polynomial.roots e).trans
    (roots_blocks (fun p : Gates.Flag × F => single (state x) p.1) (30:ℂ)⁻¹)

#print axioms gram_spectrum
end FiveQubit.FinalPurity
