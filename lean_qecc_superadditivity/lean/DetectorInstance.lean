import DetectorSpace
open WithLp
noncomputable section
namespace QECDetector
variable {κ : Type*} [Fintype κ]
theorem weight_nontrivial [Nontrivial κ] : Nontrivial (WeightSpace κ) := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne κ
  let v : EuclideanSpace ℂ (κ × κ) := toLp 2 (fun p =>
    if p.1 = i ∧ p.2 = j ∨ p.1 = j ∧ p.2 = i then (1:ℂ) else 0)
  have hv : v ∈ weightSubspace κ := by
    constructor
    · intro a b
      by_cases ai : a=i <;> by_cases aj : a=j <;> by_cases bi : b=i <;> by_cases bj : b=j <;>
        simp [v,ai,aj,bi,bj]
    · intro a
      by_cases h : a=i
      · subst a; simp [v, hij, Ne.symm hij]
      · simp [v, h]
  refine ⟨⟨⟨v,hv⟩,0,fun hz => ?_⟩⟩
  have hh := congrArg (fun u : WeightSpace κ => u.val (i,j)) hz
  simpa [v] using hh

instance [Nontrivial κ] : Nontrivial (WeightSpace κ) := weight_nontrivial

end QECDetector

