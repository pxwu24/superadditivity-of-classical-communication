import SingleProjected

/-! Supremum definition of the defect and its specialization in Theorem 1. -/
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder BigOperators
noncomputable section
namespace QECVerification

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
variable {d n : ℕ} [NeZero d] [NeZero n]

def gramDeviation (E : κ → Matrix (Fin n) (Fin d) ℂ) (x : Fin d → ℂ) : ℝ :=
  ∑ i, rowOverlap ((errorVectors E x)ᴴ * errorVectors E x) i

/-- The manuscript's square root of the supremum of the squared overlaps. -/
def knillLaflammeDefect (E : κ → Matrix (Fin n) (Fin d) ℂ) : ℝ :=
  Real.sqrt (sSup (Set.range (fun x : {x : Fin d → ℂ // star x ⬝ᵥ x = 1} => gramDeviation E x.val)))

theorem deviation_le_defect_sq (E : κ → Matrix (Fin n) (Fin d) ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (x : Fin d → ℂ) (hx : star x ⬝ᵥ x = 1) :
    gramDeviation E x ≤ (knillLaflammeDefect E)^2 := by
  let S := Set.range (fun y : {y : Fin d → ℂ // star y ⬝ᵥ y = 1} => gramDeviation E y.val)
  have hb : BddAbove S := by
    let k : ℝ := Fintype.card κ
    have hk : 0 ≤ k := Nat.cast_nonneg _
    refine ⟨k * (k+1)^2, ?_⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    let V := errorVectors E y
    have hd (i) : (Vᴴ * V) i i = 1 := by
      change star (E i *ᵥ y) ⬝ᵥ (E i *ᵥ y) = 1
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hE, one_mulVec, hy]
    obtain ⟨z, hz, hsum, hsq, _⟩ := codeword_spectrum V hd
    have hmass : ∑ i, (1 + z i) = k := by simp [sum_add_distrib, hsum, k]
    have hbound (i) : (z i)^2 ≤ (k + 1)^2 := by
      have hi := (Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset κ)) => hz j)
        (mem_univ i)).trans_eq hmass
      have h : |z i| ≤ k + 1 := abs_le.mpr ⟨by linarith [hz i], by linarith⟩
      simpa using (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ k+1)).mpr h
    change ∑ i, rowOverlap (Vᴴ * V) i ≤ _
    rw [← hsq]
    exact (Finset.sum_le_sum (s := univ) fun i _ => hbound i).trans_eq (by simp [k])
  have hle : gramDeviation E x ≤ sSup S := le_csSup hb ⟨⟨x,hx⟩,rfl⟩
  have hnonneg : 0 ≤ gramDeviation E x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  unfold knillLaflammeDefect
  rw [Real.sq_sqrt (hnonneg.trans hle)]
  exact hle

theorem one_use_theorem_one (U : κ → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ * J = 1) :
    let C := knillLaflammeDefect (fun i => (U i : Physical n) * J)
    Real.log (Fintype.card κ) - Real.log (1 + C^2/Fintype.card κ) ≤ projectedMinimum U J hJ ∧
    ∀ c : ℝ, C ≤ c → c ≤ 1 →
      Real.log (Fintype.card κ) - QECSpectrum.g (-c)/Fintype.card κ ≤ projectedMinimum U J hJ := by
  let E := fun i => (U i : Physical n) * J
  have hE (i) : (E i)ᴴ * E i = 1 := by
    dsimp [E]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U i : Physical n)ᴴ,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul, hJ]
  have h := projected_minimum_bounds U J hJ (deviation_le_defect_sq E hE)
  exact ⟨h.1, fun c hCc hc => h.2 c (Real.sqrt_nonneg _) hCc hc⟩

#print axioms one_use_theorem_one

end QECVerification
