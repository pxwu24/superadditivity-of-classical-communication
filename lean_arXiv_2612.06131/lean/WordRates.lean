import WordKraus
import BlockRates

/-! The normalized Holevo information of every trace-preserving finite
Kraus channel has a limit bounded below by its two-use rate. Both the
independent input embedding and the finite-output entropy bound are proved
for the literal tensor-word operators. -/
namespace QECShor.WordKraus
open BlockEnsembles Matrix Finset Filter
open scoped Topology Matrix BigOperators ComplexOrder
noncomputable section
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]
  [Nonempty I] [Nonempty O]

private def densityAt {D : Type} [Fintype D] [DecidableEq D] (j : D) : Density D :=
  ⟨Matrix.diagonal (fun i => if i=j then (1:ℂ) else 0),
    Matrix.PosSemidef.diagonal (fun i => by split <;> simp),
    by simp [Matrix.trace_diagonal]⟩

def wordChannel (V : K → Matrix O I ℂ) (h : ∑ s, (V s)ᴴ * V s = 1) (n : ℕ)
    (X : Density (Fin n → I)) : Density (Fin n → O) :=
  ⟨action V n X.val, action_density V h n X.val X.property.1 X.property.2⟩

def joinWords (m n : ℕ) (x : Density (Fin m → I)) (y : Density (Fin n → I)) :
    Density (Fin (m+n) → I) := pull (Fin.appendEquiv m n).symm (tensor x y)

theorem wordChannel_product (V : K → Matrix O I ℂ) (h : ∑ s, (V s)ᴴ * V s = 1) (m n : ℕ)
    (x : Density (Fin m → I)) (y : Density (Fin n → I)) :
    pull (Fin.appendEquiv m n) (wordChannel V h (m+n) (joinWords m n x y)) =
      tensor (wordChannel V h m x) (wordChannel V h n y) := by
  apply Subtype.ext
  apply action_append V m n
  ext i j
  simp [joinWords,pull,tensor]

theorem memoryless_regularized_rate (V : K → Matrix O I ℂ) (h : ∑ s, (V s)ᴴ * V s = 1) :
    ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi (wordChannel V h) n / n) atTop (𝓝 R) ∧
      blockChi (wordChannel V h) 2 / 2 ≤ R := by
  letI (n : ℕ) : Nonempty (Density (Fin n → I)) :=
    ⟨densityAt (fun _ => Classical.choice (inferInstance : Nonempty I))⟩
  exact regularized_rate (wordChannel V h) joinWords (wordChannel_product V h)

#print axioms memoryless_regularized_rate
end
end QECShor.WordKraus
