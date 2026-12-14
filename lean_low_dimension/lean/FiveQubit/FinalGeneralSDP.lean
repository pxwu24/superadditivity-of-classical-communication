import FiveQubit.Dual
import FiveQubit.State

/-! Lower-bound PPT relaxation in arbitrary dimensions. These statements isolate
all geometric inputs, including the strong duality and de Finetti hypotheses. -/
open Matrix Finset FiveQubit.Dual
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace FiveQubit.GeneralSDP

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
  (S : Matrix (A × B) I ℂ) (F : Matrix I I ℂ)

/-- A primal minimizer is used only where explicitly indicated. -/
def Feasible (X : State I) : Prop := (J S X.mat).PosSemidef

def Certificate (l : ℝ) : Prop :=
  ∃ Y : Matrix (A × B) (A × B) ℂ, Y.PosSemidef ∧ (F - l • (1 : Matrix I I ℂ) - adj S Y).PosSemidef

def IsValue (v : ℝ) : Prop :=
  (∃ X, Feasible S X ∧ (F * X.mat).trace.re = v) ∧
    ∀ X, Feasible S X → v ≤ (F * X.mat).trace.re

theorem weak_duality {l : ℝ} (hc : Certificate S F l) (X : State I)
    (hx : Feasible S X) : l ≤ (F * X.mat).trace.re := by
  obtain ⟨Y, hY, hcert⟩ := hc
  have h := trace_pair_nonneg hcert X.psd
  have ht := trace_pair_nonneg hY hx
  rw [sub_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_sub,
    trace_smul, X.tr_one, adj_trace, Complex.sub_re, Complex.sub_re,
    Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h
  linarith

omit [DecidableEq I] in
theorem relaxation {v : ℝ} (hv : IsValue S F v)
    {x : I → ℂ} {a : A → ℂ} {b : B → ℂ} (hx : (projector x).trace = 1)
    (hs : S *ᵥ x = tensor a b) :
    v ≤ (F * projector x).trace.re :=
  hv.2 ⟨_, projector_psd x, hx⟩ (product_feasible hs)

theorem certificate_iff_of_attainment {v : ℝ} (hv : IsValue S F v)
    (attained : Certificate S F v) (l : ℝ) :
    Certificate S F l ↔ l ≤ v := by
  constructor
  · obtain ⟨X,hx,rfl⟩ := hv.1
    exact fun h => weak_duality S F h X hx
  · intro hl
    obtain ⟨Y,hY,h⟩ := attained
    refine ⟨Y,hY,?_⟩
    have he : F - l • (1 : Matrix I I ℂ) - adj S Y =
        F - v • (1 : Matrix I I ℂ) - adj S Y + (v - l) • (1 : Matrix I I ℂ) := by
      rw [sub_smul]
      abel
    rw [he]
    exact h.add (PosSemidef.one.smul (sub_nonneg.mpr hl))

/-- Dimension ratio written as a product. Here k is the input dimension. -/
def ratio (k r n : ℕ) : ℝ :=
  ∏ i ∈ range (k-1), (1 - (r : ℝ) / ((n : ℝ) + (i : ℝ) + 1))

theorem ratio_lower {k r n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    1 - (k : ℝ) * r / n ≤ ratio k r n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
  have hfactor (i : ℕ) :
      1 - (r : ℝ) / n ≤ 1 - (r : ℝ) / ((n : ℝ) + (i : ℝ) + 1) := by
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hn'
      (by linarith [Nat.cast_nonneg (α := ℝ) i])) 1
  have aux (j : ℕ) : 1 - (j : ℝ) * r / n ≤
      ∏ i ∈ range j, (1 - (r : ℝ) / ((n : ℝ) + (i : ℝ) + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, Nat.cast_succ]
      have hnn := sub_nonneg.mpr ((div_le_one hn').mpr hr')
      have hp := prod_nonneg (s := range j) (fun i _ => hnn.trans (hfactor i))
      refine le_trans ?_ (mul_le_mul ih (hfactor j) hnn hp)
      have h : 0 ≤ (j : ℝ) * r / n * (r / (n : ℝ)) := by positivity
      rw [add_mul, one_mul, add_div]
      linarith only [h]
  refine le_trans ?_ (aux (k-1))
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity))
    hn'.le) _

/-- Operator norm estimates apply also to unnormalized positive operators. -/
theorem expectation_upper (hF : F.IsHermitian) {X : Matrix I I ℂ}
    (hX : X.PosSemidef) : (F * X).trace.re ≤ ‖F‖ * X.trace.re := by
  have h := order_of_norm hF le_rfl
  have he := trace_pair_nonneg (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)) hX
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at he
  linarith

theorem expectation_lower (hF : F.IsHermitian) (X : State I) :
    -‖F‖ ≤ (F * X.mat).trace.re := by
  have he := expectation_upper (-F) hF.neg X.psd
  rw [Matrix.neg_mul, trace_neg, Complex.neg_re, norm_neg, X.tr_one,
    Complex.one_re, mul_one] at he
  linarith


omit [DecidableEq I] in
theorem squares (T : Matrix I I ℂ) (x : I → ℂ) :
    (Tᴴ * T * projector x).trace.re = ∑ i, ‖(T *ᵥ x) i‖ ^ 2 := by
  rw [Matrix.trace_mul_cycle Tᴴ T (projector x), Matrix.trace_mul_cycle (projector x) Tᴴ T]
  unfold projector
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A dual certificate gives a single pair of factors valid simultaneously
for all power vectors. Normalization of the input is unnecessary. -/
theorem sum_of_squares {l : ℝ} (hc : Certificate S F l) :
    ∃ (T : Matrix I I ℂ) (U : Matrix (A × B) (A × B) ℂ),
      ∀ x a b, S *ᵥ x = tensor a b →
      (F * projector x).trace.re - l * (projector x).trace.re =
        (∑ i, ‖(T *ᵥ x) i‖ ^ 2) + ∑ j, ‖(U *ᵥ tensor (star a) b) j‖ ^ 2 := by
  classical
  obtain ⟨Y,hY,h⟩ := hc
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [Matrix.star_eq_conjTranspose] at hT hU
  refine ⟨T,U,?_⟩
  intro x a b hs
  rw [← squares, ← squares, ← hT, ← hU, sub_mul, sub_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_sub, trace_sub, trace_smul, adj_trace, J_pure, hs,
    pt_projector_tensor, Complex.sub_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

/-- Explicit interface for the de Finetti ingredient. ξ is the r-body
marginal and τ is a mixture of coherent states. For the estimate we need
only that the product minimum m bounds the expectation at τ from below. -/
def Comparison (δ v m : ℝ) : Prop :=
  ∃ (ξ τ : State I) (α : Matrix I I ℂ), α.PosSemidef ∧ α.trace.re = 1 - δ ∧
      δ • (τ.mat - ξ.mat) = α - (1 - δ) • ξ.mat ∧
      v = (F * ξ.mat).trace.re ∧ m ≤ (F * τ.mat).trace.re

theorem estimate {k r n : ℕ} (hn : 0 < n) (hr : r ≤ n)
    {m v : ℝ} (hF : F.IsHermitian) (hc : Comparison F (ratio k r n) v m) :
    m ≤ v + 4 * ((k : ℝ) * r / n) * ‖F‖ := by
  let δ := ratio k r n
  let u := (k : ℝ) * r / n
  have hd : 1 - u ≤ δ := ratio_lower hn hr
  change Comparison F δ v m at hc
  obtain ⟨ξ, τ, α, hα, ht, he, rfl, hm⟩ := hc
  have lo := expectation_lower F hF ξ
  have hi := expectation_upper F hF τ.psd
  rw [τ.tr_one, Complex.one_re, mul_one] at hi
  have hnorm := norm_nonneg F
  change m ≤ _ + 4 * u * ‖F‖
  by_cases hu : u ≤ 1 / 2
  · have ha := expectation_upper F hF hα
    rw [ht] at ha
    have hnδ : 0 ≤ 1 - δ := by rw [← ht]; exact (Complex.nonneg_iff.mp hα.trace_nonneg).1
    have hδ : 1 / 2 ≤ δ := by linarith
    have heq := congrArg (fun Z => (F * Z).trace.re) he
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul,
      Complex.smul_re, Complex.sub_re, smul_eq_mul] at heq
    change δ * ((F * τ.mat).trace.re - (F * ξ.mat).trace.re) =
      (F * α).trace.re - (1 - δ) * (F * ξ.mat).trace.re at heq
    have diff : δ * ((F * τ.mat).trace.re - (F * ξ.mat).trace.re) ≤
        2 * (1 - δ) * ‖F‖ := by
      linarith only [heq, ha, mul_le_mul_of_nonneg_left lo hnδ]
    have hu0 : 0 ≤ u := by unfold u; positivity
    have hb : 2 * (1 - δ) * ‖F‖ ≤ δ * (4 * u * ‖F‖) := by
      linarith only [mul_le_mul_of_nonneg_right hd hnorm,
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hu0 hnorm)]
    have hc := (mul_le_mul_iff_right₀ (by linarith : 0 < δ)).mp (diff.trans hb)
    linarith only [hm, hc]
  · have hu := le_of_not_ge hu
    linarith only [mul_le_mul_of_nonneg_right hu hnorm, hm, hi, lo]

omit [DecidableEq I] in
/-- Monotonicity given a value-preserving reduction of feasible points.
It suffices to reduce the upper-level minimizer. -/
theorem monotone_of_reduction {I' A' B' : Type} [Fintype I'] [Fintype A'] [Fintype B']
    (S' : Matrix (A' × B') I' ℂ) (F' : Matrix I' I' ℂ)
    {v w : ℝ} (hv : IsValue S F v) (hw : IsValue S' F' w)
    (reduce : ∀ X, Feasible S' X → ∃ Y, Feasible S Y ∧
      (F * Y.mat).trace.re = (F' * X.mat).trace.re) : v ≤ w := by
  obtain ⟨X,hx,rfl⟩ := hw.1
  obtain ⟨Y, hy, he⟩ := reduce X hx
  exact (hv.2 Y hy).trans_eq he

/-- Consequence at a fixed level. F is the level-n operator and G is the
level-r operator. A lifted minimizer of the product objective, a comparison
for the minimizing marginal and an optimal dual solution are explicit inputs. -/
theorem hierarchy {D : Type} [Fintype D] [DecidableEq D]
    (G : Matrix D D ℂ) (hG : G.IsHermitian) {k r n : ℕ} (hn : 0 < n) (hr : r ≤ n)
    {v m : ℝ} (hv : IsValue S F v)
    {x : I → ℂ} {a : A → ℂ} {b : B → ℂ} (hx : (projector x).trace = 1)
    (hs : S *ᵥ x = tensor a b) (hm : (F * projector x).trace.re = m)
    (hc : Comparison G (ratio k r n) v m) (attained : Certificate S F v) :
    v ≤ m ∧ m ≤ v + 4 * ((k : ℝ) * r / n) * ‖G‖ ∧
      ∀ l : ℝ, 4 * (k : ℝ) * r * ‖G‖ ≤ n * (m - l) → Certificate S F l := by
  have hb := estimate G hn hr hG hc
  refine ⟨(relaxation S F hv hx hs).trans_eq hm, hb, ?_⟩
  intro l hl
  apply (certificate_iff_of_attainment S F hv attained l).mpr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 4 * ((k : ℝ) * r / n) * ‖G‖ ≤ m - l := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hn']
    linarith
  linarith

end FiveQubit.GeneralSDP

