import BlockEnsembles
import Regularization
import Mathlib.Logic.Equiv.Fin.Basic

/-! Fekete regularization for finite-dimensional matrix outputs. The
only composition law concerns independent product inputs. Entropy
additivity, the Holevo bounds, and convergence of normalized rates are
derived. -/
namespace QECShor.BlockEnsembles
open Matrix Finset Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
variable {A B X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def pull (e : A ≃ B) (a : Density B) : Density A :=
  ⟨a.val.submatrix e e, a.property.1.submatrix e, (Equiv.sum_comp e (fun i => a.val i i)).trans a.property.2⟩

theorem pull_mixture (e : A ≃ B) {K : Type} [Fintype K] (w : Probability K) (f : K → Density B) :
    mixture w (fun i => pull e (f i)) = pull e (mixture w f) := by
  apply Subtype.ext
  ext i j
  simp [mixture,pull,OneCoherent.averageMatrix, Matrix.sum_apply,Matrix.submatrix_apply, Matrix.smul_apply]

theorem pull_information (e : A ≃ B) (f : X → Density B) (g : Signals X) :
    information entropy (@mixture _ _) (pull e ∘ f) g = information entropy (@mixture _ _) f g := by
  have ent (z : Density B) : entropy (pull e z) = entropy z := vonNeumannEntropy_submatrix_equiv e _ _
  unfold information
  change entropy (mixture g.w (fun i => pull e (f (g.states i)))) -
    ∑ i, g.w.p i * entropy (pull e (f (g.states i))) = _
  rw [pull_mixture e g.w (fun i => f (g.states i)),ent]
  simp only [ent]
  rfl

theorem pull_chi (e : A ≃ B) (f : X → Density B) :
    chi entropy (@mixture _ _) (pull e ∘ f) = chi entropy (@mixture _ _) f := by
  unfold chi
  rw [show information entropy (@mixture _ _) (pull e ∘ f) = information entropy (@mixture _ _) f from
    funext (pull_information e f)]

variable {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
  {Input : ℕ → Type} [∀ n, Nonempty (Input n)]
  (F : ∀ n, Input n → Density (Fin n → O))

def blockChi (n : ℕ) := chi entropy (@mixture _ _) (F n)
theorem blockChi_bdd : BddAbove (Set.range fun n : ℕ => blockChi F n / n) := by
  refine ⟨Real.log (Fintype.card O), ?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,div_zero]
    apply Real.log_nonneg
    exact_mod_cast (Fintype.card_pos (α:=O) : 1 ≤ Fintype.card O)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').2
  let x : Signals (Input n) := ⟨Unit,inferInstance,uniform Unit,fun _ => Classical.choice inferInstance⟩
  apply csSup_le ⟨_, Set.mem_range_self x⟩
  rintro _ ⟨e,rfl⟩
  simpa [Fintype.card_fun,Real.log_pow,mul_comm] using information_upper (F n) e

theorem blockChi_superadditive
    (join : ∀ m n, Input m → Input n → Input (m+n))
    (memoryless : ∀ m n x y, pull (Fin.appendEquiv m n) (F (m+n) (join m n x y)) =
      tensor (F m x) (F n y)) :
    ∀ m n, blockChi F m + blockChi F n ≤ blockChi F (m+n) := by
  intro m n
  have h := holevo_product_lower (F m) (F n) (pull (Fin.appendEquiv m n) ∘ F (m+n))
    (join m n) (memoryless m n)
  rwa [pull_chi] at h

theorem regularized_rate
    (join : ∀ m n, Input m → Input n → Input (m+n))
    (memoryless : ∀ m n x y, pull (Fin.appendEquiv m n) (F (m+n) (join m n x y)) =
      tensor (F m x) (F n y)) :
    ∃ R : ℝ, Tendsto (fun n : ℕ => blockChi F n / n) atTop (𝓝 R) ∧ blockChi F 2 / 2 ≤ R := by
  have hadd := blockChi_superadditive F join memoryless
  have hb := blockChi_bdd F
  have hs : Subadditive (fun n => -blockChi F n) := by
    intro m n; linarith [hadd m n]
  have hb' : BddBelow (Set.range fun n : ℕ => -blockChi F n / n) := by
    obtain ⟨t,ht⟩ := hb
    refine ⟨-t, ?_⟩
    rintro _ ⟨n,rfl⟩
    change -t ≤ -(blockChi F n) / (n:ℝ)
    simpa only [neg_div] using neg_le_neg (ht (Set.mem_range_self n))
  have lim : Tendsto (fun n : ℕ => blockChi F n / n) atTop (𝓝 (-hs.lim)) := by
    simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb').neg
  exact ⟨_, lim, by simpa using QECRegularization.block_rate hadd hb lim (k := 2) (by decide)⟩

#print axioms regularized_rate
end
end QECShor.BlockEnsembles
