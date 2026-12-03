import FlagBlocks
import QICLean.Analysis.EntropyDecomposition

/-! Product ensembles give superadditivity of the optimized Holevo
information for any pair of matrix channels that act independently on
product inputs. All optimizations allow arbitrary finite alphabets. -/
namespace QECShor.BlockEnsembles
open Matrix Finset
open scoped Matrix ComplexOrder Kronecker BigOperators
noncomputable section
abbrev Density (A : Type) [Fintype A] := {X : Matrix A A ℂ // X.PosSemidef ∧ X.trace = 1}
variable {A B C X Y Z : Type} [Fintype A] [Fintype B] [Fintype C]
def entropy [DecidableEq A] (a : Density A) := vonNeumannEntropy _ a.property.1.isHermitian
def mixture : Mix (Density A) := fun {_} _ w a =>
  ⟨OneCoherent.averageMatrix w.p (fun i => (a i).val),
   OneCoherent.averageMatrix_posSemidef _ _ w.nonneg (fun i => (a i).property.1),
   OneCoherent.averageMatrix_trace_one _ _ w.total (fun i => (a i).property.2)⟩
def tensor (a : Density A) (b : Density B) : Density (A × B) :=
  ⟨a.val ⊗ₖ b.val, a.property.1.kronecker b.property.1,
    by rw [Matrix.trace_kronecker, a.property.2, b.property.2, mul_one]⟩
theorem entropy_tensor [DecidableEq A] [DecidableEq B] (a : Density A) (b : Density B) :
    entropy (tensor a b) = entropy a + entropy b :=
  vonNeumannEntropy_kronecker a.property.1 b.property.1 a.property.2 b.property.2

def jointWeights {α β : Type} [Fintype α] [Fintype β] (p : Probability α) (q : Probability β) :
    Probability (α × β) where
  p z := p.p z.1 * q.p z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

theorem mixture_tensor {α β : Type} [Fintype α] [Fintype β] (p : Probability α) (q : Probability β)
    (f : α → Density A) (g : β → Density B) :
    mixture (jointWeights p q) (fun z => tensor (f z.1) (g z.2)) =
      tensor (mixture p f) (mixture q g) := by
  apply Subtype.ext
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [mixture, OneCoherent.averageMatrix, tensor, jointWeights, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Complex.real_smul,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def jointSignals (f : X → Y → Z) (e : Signals X) (e' : Signals Y) : Signals Z :=
  ⟨e.label × e'.label, inferInstance, jointWeights e.w e'.w, fun z => f (e.states z.1) (e'.states z.2)⟩

variable [DecidableEq A] [DecidableEq B]
theorem product_information (f : X → Density A) (g : Y → Density B) (h : Z → Density (A × B))
    (join : X → Y → Z) (indep : ∀ x y, h (join x y) = tensor (f x) (g y))
    (e : Signals X) (e' : Signals Y) :
    information entropy (@mixture _ _) h (jointSignals join e e') =
      information entropy (@mixture _ _) f e + information entropy (@mixture _ _) g e' := by
  change entropy (mixture (jointWeights e.w e'.w)
    (fun z : e.label × e'.label => h (join (e.states z.1) (e'.states z.2)))) -
    (∑ z : e.label × e'.label, (e.w.p z.1 * e'.w.p z.2) * entropy (h (join (e.states z.1) (e'.states z.2)))) =
    (entropy (mixture e.w (f ∘ e.states)) - ∑ i, e.w.p i * entropy (f (e.states i))) +
    (entropy (mixture e'.w (g ∘ e'.states)) - ∑ j, e'.w.p j * entropy (g (e'.states j)))
  simp only [indep]
  rw [mixture_tensor e.w e'.w (fun i => f (e.states i)) (fun j => g (e'.states j))]
  simp only [entropy_tensor, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have left : (∑ i, ∑ j, e.w.p i * e'.w.p j * entropy (f (e.states i))) =
      ∑ i, e.w.p i * entropy (f (e.states i)) := by
    simp_rw [mul_right_comm (e.w.p _) (e'.w.p _) _, ← Finset.mul_sum, e'.w.total, mul_one]
  have right : (∑ i, ∑ j, e.w.p i * e'.w.p j * entropy (g (e'.states j))) =
      ∑ j, e'.w.p j * entropy (g (e'.states j)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, e.w.total, one_mul]
  rw [left, right]
  unfold Function.comp
  ring

theorem information_upper [Nonempty A] (f : X → Density A) (e : Signals X) :
    information entropy (@mixture _ _) f e ≤ Real.log (Fintype.card A) := by
  let a := mixture e.w (f ∘ e.states)
  let eqv := (Fintype.equivFin A).symm
  have ha : (a.val.submatrix eqv eqv).trace = 1 :=
    (Equiv.sum_comp eqv (fun i => a.val i i)).trans a.property.2
  have hm := vonNeumannEntropy_le_log_dim ⟨a.property.1.submatrix eqv, ha⟩
    (Fintype.card_pos (α := A))
  rw [vonNeumannEntropy_submatrix_equiv eqv a.val a.property.1.isHermitian] at hm
  have hp : 0 ≤ ∑ i, e.w.p i * entropy (f (e.states i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (e.w.nonneg i)
      (vonNeumannEntropy_nonneg_of_posSemidef_trace_one (f (e.states i)).property.1 (f (e.states i)).property.2)
  exact (sub_le_self _ hp).trans hm

theorem holevo_product_lower [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (f : X → Density A) (g : Y → Density B) (h : Z → Density (A × B))
    (join : X → Y → Z) (indep : ∀ x y, h (join x y) = tensor (f x) (g y)) :
    chi entropy (@mixture _ _) f + chi entropy (@mixture _ _) g ≤ chi entropy (@mixture _ _) h := by
  let seed {K : Type} [Nonempty K] : Signals K :=
    ⟨Unit, inferInstance, uniform Unit, fun _ => Classical.choice inferInstance⟩
  have hb : BddAbove (Set.range (information entropy (@mixture _ _) h)) :=
    ⟨_, fun _ ⟨e,he⟩ => he ▸ information_upper h e⟩
  have hsum (e : Signals X) (e' : Signals Y) :
      information entropy (@mixture _ _) f e + information entropy (@mixture _ _) g e' ≤
        chi entropy (@mixture _ _) h := by
    rw [← product_information f g h join indep e e']
    exact le_csSup hb (Set.mem_range_self _)
  apply le_sub_iff_add_le.mp
  apply csSup_le ⟨_, Set.mem_range_self (seed (K:=X))⟩
  rintro _ ⟨e,rfl⟩
  apply le_sub_comm.mp
  apply csSup_le ⟨_, Set.mem_range_self (seed (K:=Y))⟩
  rintro _ ⟨e',rfl⟩
  linarith [hsum e e']

#print axioms holevo_product_lower
end
end QECShor.BlockEnsembles
