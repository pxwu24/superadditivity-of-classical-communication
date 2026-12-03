import OperationalChannelWord
import QIT.Core.Channel

/-! The CPTP channel and the tensor powers used by the operational coding
theorem coincide with the manuscript's normalized matrix Kraus action. -/
namespace QECOperational
open Matrix Finset QECShor.WordKraus
open scoped Matrix
noncomputable section
variable {I O K : Type} [Fintype I] [Fintype O] [Fintype K] [DecidableEq I] [DecidableEq O]

def ofKraus (V : K → Matrix O I ℂ) (h : ∑ k, (V k)ᴴ * V k = 1) : QIT.Channel I O where
  map := QIT.MatrixMap.ofKraus V
  completelyPositive := QIT.MatrixMap.ofKraus_completelyPositive V
  tracePreserving := QIT.MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one V
    (by simpa only [QIT.MatrixMap.krausAdjoint,Matrix.mul_one] using h)
  mapsPositive := QIT.MatrixMap.ofKraus_mapsPositive V

/-- Right-associated tensor labels and the finite word have the same coordinates. -/
def labels (A : Type) : (n : ℕ) → QIT.TensorPower A n ≃ (Fin n → A)
  | 0 => ⟨fun _ i => i.elim0, fun _ => PUnit.unit, fun _ => rfl,
      fun _ => funext fun i => i.elim0⟩
  | n+1 => ((Equiv.refl A).prodCongr (labels A n)).trans
      (Fin.consEquiv (fun _ : Fin (n+1) => A))

private theorem labels_head {A : Type} {n : ℕ} (a : A) (s : QIT.TensorPower A n) :
    labels A (n+1) (a,s) 0 = a := by
  change ((Fin.cons a (labels A n s) : Fin (n+1) → A) 0) = a
  simp

private theorem labels_tail {A : Type} {n : ℕ} (a : A) (s : QIT.TensorPower A n) (i : Fin n) :
    labels A (n+1) (a,s) i.succ = labels A n s i := by
  change ((Fin.cons a (labels A n s) : Fin (n+1) → A) i.succ) = labels A n s i
  simp

theorem one_coefficient (V : K → Matrix O I ℂ) (h : ∑ k,(V k)ᴴ * V k = 1)
    (i j : I) (a b : O) :
    (ofKraus V h).map (single i j 1) a b = coefficient V i j a b := by
  change (∑ k, V k * single i j (1:ℂ) * (V k)ᴴ) a b = _
  simp only [Matrix.sum_apply,sandwich_unit,coefficient]

theorem tensor_coefficients (V : K → Matrix O I ℂ) (h : ∑ k,(V k)ᴴ * V k = 1) (n : ℕ)
    (i j : QIT.TensorPower I n) (a b : QIT.TensorPower O n) :
    ((ofKraus V h).tensorPower n).map (single i j 1) a b =
      ∏ l, coefficient V (labels I n i l) (labels I n j l) (labels O n a l) (labels O n b l) := by
  induction n with
  | zero =>
    cases i; cases j; cases a; cases b
    change (single PUnit.unit PUnit.unit (1:ℂ)) PUnit.unit PUnit.unit = _
    simp
  | succ n ih =>
    obtain ⟨i,is⟩ := i
    obtain ⟨j,js⟩ := j
    obtain ⟨a,as⟩ := a
    obtain ⟨b,bs⟩ := b
    change ((ofKraus V h).prod ((ofKraus V h).tensorPower n)).map
      (single (i,is) (j,js) 1) (a,as) (b,bs) = _
    rw [QIT.single_prod_eq_kronecker_single i j is js,QIT.Channel.prod_map_kronecker]
    change (ofKraus V h).map (single i j 1) a b *
      ((ofKraus V h).tensorPower n).map (single is js 1) as bs = _
    rw [one_coefficient,ih,Fin.prod_univ_succ]
    simp only [labels_head,labels_tail]

theorem word_compatibility (V : K → Matrix O I ℂ) (h : ∑ k,(V k)ᴴ * V k = 1)
    (n : ℕ) (X : QIT.CMatrix (QIT.TensorPower I n)) :
    ((ofKraus V h).tensorPower n).map X =
      (action V n (X.submatrix (labels I n).symm (labels I n).symm)).submatrix (labels O n) (labels O n) :=
  word_transport n (labels I n) (labels O n) V _ (tensor_coefficients V h n) X

#print axioms word_compatibility
end
end QECOperational
