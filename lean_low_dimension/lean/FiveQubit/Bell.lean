import FiveQubit.Covariance

/-!
# The ordinary maximally entangled input
Only a conjugate pair of flags retains the full correlation. The other
thirty pairs erase it. Here both claims are matrix identities for the
same conditional channel as in the shifted ensemble.
-/
noncomputable section
namespace FiveQubit.Bell
open FiveQubit.Geometry FiveQubit.Readout ZMod AddChar Finset
open scoped Kronecker ComplexOrder

def diagKet {D : Type} [DecidableEq D] (x : D × D) : ℂ :=
  if x.1 = x.2 then 1 else 0

def projector (D : Type) [Fintype D] [DecidableEq D] :
    Matrix (D × D) (D × D) ℂ :=
  (Fintype.card D : ℝ)⁻¹ • Matrix.vecMulVec diagKet (star diagKet)

theorem entry {D : Type} [Fintype D] [DecidableEq D] (y x : D × D) :
    projector D y x =
      if y.1 = y.2 ∧ x.1 = x.2 then (Fintype.card D : ℂ)⁻¹ else 0 := by
  simp only [projector, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, diagKet]
  split_ifs <;> simp_all

theorem projector_trace (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    (projector D).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, entry, and_self, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem projector_sq (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    projector D * projector D = projector D := by
  ext y x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : y.1 = y.2
  · by_cases h' : x.1 = x.2
    · simp only [entry, h, h', true_and, and_true, ite_true, ite_mul, mul_ite, zero_mul,
        mul_zero, sum_ite_eq, mem_univ, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    · simp [entry,h']
  · simp [entry,h]

/-- The rank-one state |Ω⟩⟨Ω| on the two 25-dimensional inputs. -/
def input : State (K × K) where
  mat := projector K
  psd := (Matrix.posSemidef_vecMulVec_self_star diagKet).smul (by positivity)
  tr_one := projector_trace K

private def L (c : F) (u : K) (y y' x x' : F) :=
  Gates.singleW (u.1, c*u.2) y x * Gates.singleW (u.1,c*(-u.2)) y' x'

private theorem L_sum (c : F) (hc : c ≠ 0) (y y' x x' : F) :
    ∑ u, L c u y y' x x' = if y = y' ∧ x = x' then (5:ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have co (q p : F) :
      weyl q (c*p) x + weyl q (c*(-p)) x' = c*(x-x')*p := by
    unfold weyl
    ring
  have lin (q : F) : ∑ p : F, L c (q,p) y y' x x' =
      if y = x+q then
        if y' = x'+q then
          if c*(x-x') = 0 then (5:ℂ) else 0
        else 0
      else 0 := by
    by_cases h : y = x+q
    · by_cases h' : y' = x'+q
      · simp only [L, Gates.singleW, ite_eq_left h, ite_eq_left h', ← map_add_eq_mul, co,
          Gates.character_sum, Nat.cast_ofNat]
      · simp [L, Gates.singleW, h']
    · simp [L, Gates.singleW, h]
  have hq (q : F) : y = x + q ↔ q = y - x := by
    rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  simp_rw [lin, hq]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  have zero (a b : F) : c*(a-b) = 0 ↔ a = b := by
    have hz : ∀ (c a b : F), c ≠ 0 → (c*(a-b) = 0 ↔ a=b) := by decide +kernel
    exact hz c a b hc
  simp only [zero]
  by_cases h : x = x'
  · subst x'
    simp [show x + (y - x) = y by ring, eq_comm]
  · simp [h]

private theorem V_product (u z y x : K) :
    V u z y x = Gates.singleW (u.1,1*u.2) y.1 x.1 * Gates.singleW (z.1,2*z.2) y.2 x.2 := by
  simp only [V, Matrix.of_apply, one_mul, Gates.singleW, Prod.ext_iff, map_add_eq_mul]
  split_ifs <;> simp_all

private def jointV (u z : K) := V u z ⊗ₖ V (bar u) (bar z)

theorem bell_expansion :
    input.mat = (625:ℂ)⁻¹ • ∑ u : K, ∑ z : K, jointV u z := by
  ext y x
  change projector K y x = _
  have h (u z : K) :
      jointV u z y x = L 1 u y.1.1 y.2.1 x.1.1 x.2.1 * L 2 z y.1.2 y.2.2 x.1.2 x.2.2 := by
    simp only [jointV, Matrix.kroneckerMap_apply, V_product, L, bar]
    ring
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, h, ← Finset.mul_sum,
    ← Finset.sum_mul, L_sum 1 (by decide), L_sum 2 (by decide), entry,
    Fintype.card_prod, ZMod.card, Prod.ext_iff]
  split_ifs <;> norm_num <;> grind

private theorem W_sum :
    (25:ℂ)⁻¹ • (∑ u : K, W u (bar u)) = projector F := by
  ext y x
  have h (u : K) : W u (bar u) y x = L 3 u y.1 y.2 x.1 x.2 := Gates.W_product u (bar u) y x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, h, L_sum 3 (by decide),
    entry, ZMod.card]
  split <;> norm_num

private theorem branch_sum (i j : Flag) (u : K) :
    ∑ z, Gates.branch (Gates.ofFin i,Gates.ofFin j) (jointV u z) =
      if flag j = bar (flag i) ∨ u = (0,0) then (25:ℂ) • W u (bar u) else 0 := by
  simp only [jointV, Gates.output_V, ite_and, sum_ite_eq', mem_univ, ite_true]
  exact if_congr (ordinary_bell i j u) rfl rfl

/-- The entire conditional state for the ordinary Bell input. -/
theorem bell_output (i j : Flag) :
    (Gates.pair input (Gates.ofFin i,Gates.ofFin j)).mat =
      if flag j = bar (flag i) then projector F else (25:ℂ)⁻¹ • (1 : Matrix K K ℂ) := by
  change Gates.branch (Gates.ofFin i,Gates.ofFin j) input.mat = _
  rw [bell_expansion, Gates.branch_smul, Gates.branch_sum]
  simp_rw [Gates.branch_sum, branch_sum]
  by_cases h : flag j = bar (flag i)
  · simp only [h, true_or, ite_true, ← smul_sum]
    rw [smul_smul, show (625:ℂ)⁻¹ * 25 = (25:ℂ)⁻¹ by norm_num]
    exact W_sum
  · simp only [h, false_or, ite_false, sum_ite_eq', mem_univ, ite_true]
    rw [show bar (0,0) = (0,0) by decide, W_zero, smul_smul]
    norm_num

theorem bell_entropy (i j : Flag) :
    (Gates.pair input (Gates.ofFin i,Gates.ofFin j)).entropy =
      if flag j = bar (flag i) then 0 else Real.log 25 := by
  by_cases h : flag j = bar (flag i)
  · rw [ite_eq_left h, ← Real.log_one]
    apply State.entropy_of_scaled_projection _ _ (by norm_num)
    rw [bell_output, ite_eq_left h, one_smul, projector_sq]
  · rw [ite_eq_right h]
    apply State.entropy_of_scaled_projection _ _ (by norm_num)
    rw [bell_output, ite_eq_right h, smul_mul_assoc, Matrix.one_mul]
    ext y x
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
    ring

theorem bell_row (i : Flag) :
    ∑ j : Flag, (Gates.pair input (Gates.ofFin i,Gates.ofFin j)).entropy = 5 * Real.log 25 := by
  obtain ⟨j,hj,_⟩ := conjugate_unique i
  have hf (k : Flag) : flag k = bar (flag i) ↔ k = j := by
    rw [← hj]
    exact ⟨flag_inj k j, congrArg flag⟩
  have row (k : Flag) : (Gates.pair input (Gates.ofFin i,Gates.ofFin k)).entropy =
      Real.log 25 - (if k = j then Real.log 25 else 0) := by
    simp only [bell_entropy, hf]
    split <;> simp
  simp_rw [row]
  rw [sum_sub_distrib, sum_const, sum_ite_eq', ite_eq_left (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem bell_mean :
    ((∑ i : Flag, ∑ j : Flag, (Gates.pair input (Gates.ofFin i,Gates.ofFin j)).entropy) / 36) =
      (5/3:ℝ) * Real.log 5 := by
  simp_rw [bell_row]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (25:ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

#print axioms bell_output
#print axioms bell_mean
end FiveQubit.Bell

