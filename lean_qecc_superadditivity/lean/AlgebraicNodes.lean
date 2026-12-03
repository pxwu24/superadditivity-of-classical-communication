import ConstructionFejer
import ConstructionPhases
import Mathlib.NumberTheory.Niven

/-! Algebraicity of the actual rotation entries, Fourier nodes and
positive scalar weights. The indices and dimensions are symbolic. -/
namespace QECC.Construction
open Real Finset Complex
noncomputable section
private theorem nat_alg (n : ℕ) : IsAlgebraic ℤ (n:ℝ) := isAlgebraic_natCast _
private theorem div_alg {a b : ℝ} (h : IsAlgebraic ℤ a) (k : IsAlgebraic ℤ b) :
    IsAlgebraic ℤ (a/b) := by rw [div_eq_mul_inv]; exact h.mul k.inv

theorem algebraic_node_cos (M v q : ℕ) : IsAlgebraic ℤ (Real.cos ((q:ℝ)*nodeAngle M v)) := by
  let r : ℚ := q*((v:ℚ)+1/2)/M
  have he : (q:ℝ)*nodeAngle M v = (r:ℝ)*Real.pi := by
    unfold r nodeAngle
    push_cast
    ring
  rw [he]
  exact Real.isAlgebraic_cos_rat_mul_pi r

theorem algebraic_fraction (M v : ℕ) : IsAlgebraic ℤ ((1+Real.cos (nodeAngle M v))/2) := by
  have h : IsAlgebraic ℤ (Real.cos (nodeAngle M v)) := by simpa using algebraic_node_cos M v 1
  exact div_alg (isAlgebraic_one.add h) (nat_alg 2)

theorem algebraic_rotation_entries (M v : ℕ) :
    let z := (1+Real.cos (nodeAngle M v))/2
    IsAlgebraic ℤ (Real.sqrt z) ∧ IsAlgebraic ℤ (Real.sqrt (1-z)) := by
  let z := (1+Real.cos (nodeAngle M v))/2
  have l : 0≤z := by dsimp [z]; linarith [Real.neg_one_le_cos (nodeAngle M v)]
  have u : 0≤1-z := by dsimp [z]; linarith [Real.cos_le_one (nodeAngle M v)]
  change IsAlgebraic ℤ (Real.sqrt z) ∧ IsAlgebraic ℤ (Real.sqrt (1-z))
  constructor
  · apply IsAlgebraic.of_pow (by decide : 0<2)
    rw [Real.sq_sqrt l]
    exact algebraic_fraction M v
  · apply IsAlgebraic.of_pow (by decide : 0<2)
    rw [Real.sq_sqrt u]
    exact isAlgebraic_one.sub (algebraic_fraction M v)

private theorem sum_alg (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ n ∈ s, IsAlgebraic ℤ (f n)) :
    IsAlgebraic ℤ (∑ n ∈ s,f n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℤ (0:ℝ))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem algebraic_weights (N M v j : ℕ) :
    let z := (1+Real.cos (nodeAngle M v))/2
    IsAlgebraic ℤ (((j:ℝ)+1)*(1-z)^j * weight N M v) := by
  have w : IsAlgebraic ℤ (weight N M v) := by
    unfold weight
    apply div_alg _ (nat_alg M)
    apply isAlgebraic_one.sub
    apply (nat_alg 2).mul
    apply sum_alg
    intro k _
    exact div_alg (algebraic_node_cos _ _ _) (((nat_alg 4).mul (((nat_alg k).add isAlgebraic_one).pow 2)).sub isAlgebraic_one)
  exact (((nat_alg j).add isAlgebraic_one).mul ((isAlgebraic_one.sub (algebraic_fraction M v)).pow j)).mul w

theorem algebraic_fourier_node (M v : ℕ) (hM : 0<M) :
    IsAlgebraic ℤ ((Complex.exp (2*Real.pi*Complex.I/M))^v) := by
  have hr := Complex.isPrimitiveRoot_exp M (Nat.ne_of_gt hM)
  exact (IsAlgebraic.of_pow hM (hr.pow_eq_one ▸ isAlgebraic_one)).pow v

#print axioms algebraic_rotation_entries
#print axioms algebraic_weights
end
end QECC.Construction
