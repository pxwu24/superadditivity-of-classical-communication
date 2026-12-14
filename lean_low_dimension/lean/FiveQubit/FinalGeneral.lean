import FiveQubit.Dual
import FiveQubit.Gates
import FiveQubit.Pure
import FiveQubit.Concavity
import FiveQubit.Orbit
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Arbitrary finite Kraus families. Entropies are in nats. -/
open Matrix Finset Real FiveQubit.Dual
open scoped ComplexOrder Kronecker
noncomputable section
namespace FiveQubit.General

variable {I D E H : Type} [Fintype I] [Fintype D] [Fintype E] [Fintype H]
  [DecidableEq I] [DecidableEq D] [DecidableEq E]

theorem gram_entropy (ρ : State D) (σ : State E) (A : Matrix D E ℂ)
    (hr : ρ.mat = A * Aᴴ) (hs : σ.mat = Aᴴ * A) : ρ.entropy = σ.entropy := by
  have h := Matrix.charpoly_mul_comm' A Aᴴ
  rw [←hr, ←hs] at h
  have hm := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    ρ.psd.isHermitian.roots_charpoly_eq_eigenvalues,
    σ.psd.isHermitian.roots_charpoly_eq_eigenvalues] at hm
  have ht := congrArg (Multiset.map (fun z : ℂ => negMulLog z.re)) hm
  simp only [Multiset.map_add, Multiset.nsmul_singleton, Multiset.map_replicate, Complex.zero_re,
    Real.negMulLog_zero, Multiset.map_map, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at ht
  have hsum := congrArg Multiset.sum ht
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add] at hsum
  exact hsum

theorem entropy_le_log_rank (ρ : State I) (R : ℕ) (hr : ρ.mat.rank ≤ R) :
    ρ.entropy ≤ log R := by
  classical
  let s := univ.filter (fun i => ρ.eig i ≠ 0)
  have hcard : s.card = ρ.mat.rank := by
    rw [ρ.psd.isHermitian.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have restrict (g : ℝ → ℝ) (h0 : g 0 = 0) :
      ∑ i ∈ s, g (ρ.eig i) = ∑ i, g (ρ.eig i) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [s] at hi
    exact (congrArg g hi).trans h0
  have hs : ∑ i ∈ s, ρ.eig i = 1 := (restrict id rfl).trans ρ.eig_sum
  have hp : 0 < s.card := card_pos.mpr (nonempty_of_sum_ne_zero (hs ▸ one_ne_zero))
  have hn : 0 < (R : ℝ) := by exact_mod_cast hp.trans_le (hcard.le.trans hr)
  have point (i : I) : (R : ℝ) * negMulLog (ρ.eig i) - ρ.eig i * (R * log R)
      ≤ 1 - R * ρ.eig i := by
    have h := negMulLog_le_one_sub_self (mul_nonneg hn.le (ρ.eig_nonneg i))
    rw [negMulLog_mul] at h
    change ρ.eig i * (-(R : ℝ) * log R) + R * negMulLog (ρ.eig i) ≤ _ at h
    linarith
  have h := sum_le_sum (s := s) (fun i _ => point i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hs, sum_sub_distrib, ← mul_sum,
    hs, sum_const, nsmul_eq_mul, restrict _ negMulLog_zero, hcard] at h
  unfold State.entropy
  exact (mul_le_mul_iff_right₀ hn).mp (by linarith [Nat.cast_le (α := ℝ) |>.mpr hr])


omit [Fintype I] [DecidableEq D] [DecidableEq E] in
/-- Composition of a trace-preserving Kraus family with an isometric encoder. -/
theorem encoded [DecidableEq H] (L : Matrix H I ℂ) (hL : Lᴴ * L = 1)
    (B : E → Matrix D H ℂ) (hB : ∑ e, (B e)ᴴ * B e = 1) :
    ∑ e, (B e * L)ᴴ * (B e * L) = 1 := by
  simp_rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum,
    ← Matrix.mul_assoc (B _)ᴴ, ← Matrix.sum_mul, hB, Matrix.one_mul, hL]

variable (K : E → Matrix D I ℂ) (hK : ∑ e, (K e)ᴴ * K e = 1)

def run (hK : ∑ e, (K e)ᴴ * K e = 1) (ρ : State I) : State D where
  mat := ∑ e, K e * ρ.mat * (K e)ᴴ
  psd := Matrix.posSemidef_sum _ fun i _ => ρ.psd.mul_mul_conjTranspose_same (K i)
  tr_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (K _) ρ.mat]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul, ρ.tr_one]

def vector (x : I → ℂ) (hx : (projector x).trace = 1) : State I :=
  ⟨_, projector_psd x, hx⟩

def columns (x : I → ℂ) : Matrix D E ℂ := Matrix.of fun i a => (K a *ᵥ x) i

omit [DecidableEq D] [DecidableEq E] in
theorem run_vector (x : I → ℂ) (hx : (projector x).trace = 1) :
    (run K hK (vector x hx)).mat = columns K x * (columns K x)ᴴ := by
  ext
  simp only [run, vector, projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    columns, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, ← Matrix.star_mulVec, Pi.star_apply]

def gram (hK : ∑ e, (K e)ᴴ * K e = 1) (x : I → ℂ) (hx : (projector x).trace = 1) : State E where
  mat := (columns K x)ᴴ * columns K x
  psd := Matrix.posSemidef_conjTranspose_mul_self _
  tr_one := by
    rw [Matrix.trace_mul_comm, ← run_vector K hK x hx]
    exact State.tr_one _


theorem one_copy [Nonempty I] (f : ℝ → ℝ) (hf : f 0 = 0) (l : ℝ)
    (hminor : ∀ x hx i, 0 < (gram K hK x hx).eig i →
      f ((gram K hK x hx).eig i) ≤ negMulLog ((gram K hK x hx).eig i))
    (htest : ∀ x hx, l ≤ ∑ i, f ((gram K hK x hx).eig i)) :
    l ≤ minOutput (run K hK) := by
  have hpure (x : I → ℂ) (hx : (projector x).trace = 1) :
      l ≤ (run K hK (vector x hx)).entropy := by
    rw [gram_entropy _ (gram K hK x hx) _ (run_vector K hK x hx) rfl]
    apply (htest x hx).trans
    apply sum_le_sum
    intro i _
    rcases ((gram K hK x hx).eig_nonneg i).eq_or_lt with h | h
    · rw [← h, hf, negMulLog_zero]
    exact hminor x hx i h
  apply le_minOutput _ (State.mixed I)
  intro ρ
  obtain ⟨v,hv,he⟩ := ρ.decomposition
  let s := fun i => run K hK (vector (v i) (hv i))
  have hr : run K hK ρ = State.blend ρ.eig ρ.eig_nonneg ρ.eig_sum s := by
    apply State.ext
    simp only [s, run, State.blend, vector, projector, he, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [sum_comm]
  rw [hr]
  refine le_trans ?_ (State.entropy_blend _ _ _ _)
  calc
    l = ∑ i, ρ.eig i * l := by rw [← sum_mul, ρ.eig_sum, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpure (v i) (hv i)) (ρ.eig_nonneg i)


/-- Two independent uses, acting on arbitrary joint inputs. -/
def pair (a : E × E) := K a.1 ⊗ₖ K a.2

omit [DecidableEq D] [DecidableEq E] [Fintype I] in
include hK in
theorem pair_complete : ∑ e, (pair K e)ᴴ * pair K e = 1 := by
  simp only [Fintype.sum_prod_type, pair, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hh : ∑ a, ∑ b, ((K a)ᴴ * K a) ⊗ₖ ((K b)ᴴ * K b) =
      (∑ a, (K a)ᴴ * K a) ⊗ₖ (∑ b, (K b)ᴴ * K b) := by
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
  rw [hh, hK, one_kronecker_one]

variable (V : Matrix I I ℂ)

def omega (p : I × I) : ℂ := Gates.scale (Fintype.card I) * V p.2 p.1

theorem omega_norm [Nonempty I] (hV : Vᴴ * V = 1) :
    (projector (omega V)).trace = 1 := by
  have hu (i : I) : ∑ j, star (V j i) * V j i = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using
      congrArg (fun A : Matrix I I ℂ => A i i) hV
  simp only [projector, trace_vecMulVec, dotProduct, Fintype.sum_prod_type, omega,
    Pi.star_apply, star_mul]
  have rearr (a b : ℂ) : a * b * (star b * star a) = (star a * a) * (star b * b) := by ring
  have hp (i : I) : ∑ j, (Fintype.card I : ℂ)⁻¹ * (star (V j i) * V j i) =
      (Fintype.card I : ℂ)⁻¹ := by rw [← mul_sum, hu, mul_one]
  simp_rw [rearr, Gates.scale_sq, hp]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- Matrix whose columns are the flattened K_b V K_aᵀ, in ordered output coordinates. -/
def products : Matrix (D × D) (E × E) ℂ :=
  Matrix.of fun i a => (K a.2 * V * (K a.1)ᵀ) i.2 i.1

omit [DecidableEq I] [DecidableEq D] [DecidableEq E] [Fintype E] [Fintype D] in
theorem pair_columns : columns (pair K) (omega V) =
    Gates.scale (Fintype.card I) • products K V := by
  ext i a
  simp only [columns, pair, products, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, omega, kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

omit [DecidableEq E] in
theorem output_rank [Nonempty I] (hV : Vᴴ * V = 1) :
    (run (pair K) (pair_complete K hK) (vector (omega V) (omega_norm V hV))).mat.rank =
      (products K V).rank := by
  rw [run_vector, rank_self_mul_conjTranspose, pair_columns]
  have hs : Gates.scale (Fintype.card I) ≠ 0 := by
    intro h
    have hh := Gates.scale_sq (Fintype.card I)
    rw [h, mul_zero] at hh
    exact (by positivity : (Fintype.card I : ℂ)⁻¹ ≠ 0) hh.symm
  have aux (c : ℂ) (M : Matrix (D × D) (E × E) ℂ) : (c • M).rank ≤ M.rank := by
    have h := rank_mul_le_right (c • (1 : Matrix (D × D) (D × D) ℂ)) M
    rw [Matrix.smul_mul, Matrix.one_mul] at h
    exact h
  refine le_antisymm (aux _ _) ?_
  have h := aux (Gates.scale (Fintype.card I))⁻¹ (Gates.scale (Fintype.card I) • products K V)
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h

omit [DecidableEq E] in
theorem two_copy [Nonempty I] (hV : Vᴴ * V = 1) (R : ℕ)
    (htest : (products K V).rank ≤ R) :
    minOutput (run (pair K) (pair_complete K hK)) ≤ log R := by
  refine (minOutput_le _ (vector (omega V) (omega_norm V hV))).trans
    (entropy_le_log_rank _ R ?_)
  exact (output_rank K hK V hV).le.trans htest

/-- The Holevo information in FiveQubit.Communication uses bits. Here we
convert the Holevo gap to nats, as in Proposition 1. This implication takes
the ensemble orbit properties at the two levels as explicit inputs. -/
theorem gap_of_orbits {X Y : Type} [Nonempty D] (N : X → State D)
    (NN : Y → State (D × D)) (x : X) (y : Y)
    (ho : OrbitProperty N) (ho₂ : OrbitProperty NN)
    (l : ℝ) (R : ℕ) (h₁ : l ≤ minOutput N) (h₂ : minOutput NN ≤ log R) :
    (chi NN - 2 * chi N) * log 2 = 2 * minOutput N - minOutput NN ∧
    2 * l - log R ≤ (chi NN - 2 * chi N) * log 2 := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h : (chi NN - 2 * chi N) * log 2 = 2 * minOutput N - minOutput NN := by
    rw [chi_of_orbit N x ho, chi_of_orbit NN y ho₂, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), sub_mul, mul_assoc,
      div_mul_cancel₀ _ hlog, div_mul_cancel₀ _ hlog]
    ring
  exact ⟨h, by rw [h]; linarith⟩

end FiveQubit.General
