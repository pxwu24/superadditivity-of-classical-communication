import WordEndpoints

/-! The regularized Holevo information bounds the optimized Holevo
information of the actual independent two-Kraus-family use. -/
namespace QECShor.WordKraus
open BlockEnsembles Matrix Finset Filter
open scoped Topology Matrix Kronecker ComplexOrder
noncomputable section
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]
  [Nonempty I] [Nonempty O]
  (V : K → Matrix O I ℂ) (h : ∑ s, (V s)ᴴ * V s=1)

def firstState (x : Density I) : Density O :=
  pull (firstBasis O).symm (wordChannel V h 1 (pull (firstBasis I) x))

def secondState (x : Density (I×I)) : Density (O×O) :=
  pull (twoBasis O).symm (wordChannel V h 2 (pull (twoBasis I) x))

theorem firstState_formula (x : Density I) : (firstState V h x).val = ∑ k,V k * x.val * (V k)ᴴ := by
  have hh := one_word_action V (pull (firstBasis I) x).val
  change (action V 1 (pull (firstBasis I) x).val).submatrix _ _ = _
  have he : (pull (firstBasis I) x).val.submatrix (firstBasis I).symm (firstBasis I).symm = x.val := by
    ext i j; simp [pull]
  simpa only [he] using hh

theorem secondState_formula (x : Density (I×I)) :
    (secondState V h x).val = ∑ k,∑ l, (V k ⊗ₖ V l) * x.val * (V k ⊗ₖ V l)ᴴ := by
  have hh := two_word_action V (pull (twoBasis I) x).val
  change (action V 2 (pull (twoBasis I) x).val).submatrix _ _ = _
  have he : (pull (twoBasis I) x).val.submatrix (twoBasis I).symm (twoBasis I).symm = x.val := by
    ext i j; simp [pull]
  simpa only [he] using hh

private theorem pull_both {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (ei : A ≃ B) (eo : C ≃ D) (f : Density A → Density C) :
    chi entropy (@mixture _ _) (fun x => pull eo.symm (f (pull ei x))) = chi entropy (@mixture _ _) f := by
  change chi entropy (@mixture _ _) (pull eo.symm ∘ (f ∘ (densityEquiv ei).symm)) = _
  rw [pull_chi,chi_input_equiv]

theorem regularized_two_use :
    ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi (wordChannel V h) n / n) atTop (𝓝 R) ∧
      chi entropy (@mixture _ _) (secondState V h) / 2 ≤ R ∧
      chi entropy (@mixture _ _) (firstState V h) = blockChi (wordChannel V h) 1 := by
  obtain ⟨r,hr,hl⟩ := memoryless_regularized_rate V h
  have h1 := pull_both (firstBasis I) (firstBasis O) (wordChannel V h 1)
  have h2 := pull_both (twoBasis I) (twoBasis O) (wordChannel V h 2)
  exact ⟨r,hr,(congrArg (·/2) h2).trans_le hl,h1⟩

#print axioms regularized_two_use
end
end QECShor.WordKraus
