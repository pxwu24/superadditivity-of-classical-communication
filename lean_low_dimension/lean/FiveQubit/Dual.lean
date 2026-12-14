import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open Matrix
open scoped ComplexOrder MatrixOrder
namespace FiveQubit.Dual

noncomputable section

variable {ι α β κ : Type*}

/-- Transposition of the first subsystem, in the chosen coordinate basis. -/
def pt (Y : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun i j => Y (j.1, i.2) (i.1, j.2)

/-- Outer product |v⟩⟨v|. No normalization is built into the definition. -/
def projector (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec v (star v)

/-- Coordinates of a simple tensor. -/
def tensor (a : α → ℂ) (b : β → ℂ) : α × β → ℂ := fun i => a i.1 * b i.2

theorem pt_projector_tensor (a : α → ℂ) (b : β → ℂ) :
    pt (projector (tensor a b)) = projector (tensor (star a) b) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt, projector, tensor, of_apply, vecMulVec_apply, Pi.star_apply, star_mul, star_star]
  ring

theorem projector_psd [Finite ι] (v : ι → ℂ) : (projector v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

variable [Fintype ι] [Fintype α] [Fintype β]

/-- For an isometry S, embed a compressed operator by zero extension and
then take the partial transpose. The identities hold for arbitrary S. -/
def J (S : Matrix (α × β) ι ℂ) (X : Matrix ι ι ℂ) : Matrix (α × β) (α × β) ℂ :=
  pt (S * X * Sᴴ)

/-- Pullback under J in the trace pairing. -/
def adj (S : Matrix (α × β) ι ℂ) (Q : Matrix (α × β) (α × β) ℂ) : Matrix ι ι ℂ :=
  Sᴴ * pt Q * S

theorem pt_trace (Q X : Matrix (α × β) (α × β) ℂ) :
    (pt Q * X).trace = (Q * pt X).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, pt, of_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

theorem adj_trace (S : Matrix (α × β) ι ℂ) (Q : Matrix (α × β) (α × β) ℂ)
    (X : Matrix ι ι ℂ) : (adj S Q * X).trace = (Q * J S X).trace := by
  unfold J adj
  rw [← pt_trace, Matrix.trace_mul_cycle' (pt Q) (S * X) Sᴴ]
  simp only [Matrix.mul_assoc]

omit [Fintype α] [Fintype β] in
theorem J_pure (S : Matrix (α × β) ι ℂ) (v : ι → ℂ) :
    J S (projector v) = pt (projector (S *ᵥ v)) := by
  unfold J projector
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem product_feasible {S : Matrix (α × β) ι ℂ} {v : ι → ℂ} {a : α → ℂ} {b : β → ℂ}
    (ht : S *ᵥ v = tensor a b) : (J S (projector v)).PosSemidef := by
  rw [J_pure, ht, pt_projector_tensor]
  exact projector_psd _

/-- Positivity of the trace pairing, without assuming that its arguments commute. -/
theorem trace_pair_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨T,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle' A Tᴴ T, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same T).trace_nonneg).1

variable [DecidableEq ι]

/-- Weak duality for the PPT relaxation in Eq. (25). -/
theorem sdp_bound {S : Matrix (α × β) ι ℂ} {M X : Matrix ι ι ℂ}
    {Q : Matrix (α × β) (α × β) ℂ} {c : ℝ} (hQ : Q.PosSemidef)
    (hcert : (c • (1 : Matrix ι ι ℂ) - (M + adj S Q)).PosSemidef)
    (hX : X.PosSemidef) (hn : X.trace = 1) (hJ : (J S X).PosSemidef) :
    (M * X).trace.re ≤ c := by
  have h := trace_pair_nonneg hcert hX
  have ht := trace_pair_nonneg hQ hJ
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, add_mul, trace_sub, trace_smul, hn,
    trace_add, adj_trace, Complex.sub_re, Complex.add_re, Complex.smul_re,
    Complex.one_re, smul_eq_mul, mul_one] at h
  linarith

/-- Apply the relaxation to a power vector split at its first copy.
The proof only requires that the embedded vector is a simple tensor. -/
theorem product_bound {S : Matrix (α × β) ι ℂ} {M : Matrix ι ι ℂ}
    {Q : Matrix (α × β) (α × β) ℂ} {v : ι → ℂ} {a : α → ℂ} {b : β → ℂ} {c : ℝ}
    (hQ : Q.PosSemidef) (hcert : (c • (1 : Matrix ι ι ℂ) - (M + adj S Q)).PosSemidef)
    (hv : (projector v).trace = 1) (ht : S *ᵥ v = tensor a b) :
    (M * projector v).trace.re ≤ c :=
  sdp_bound hQ hcert (projector_psd v) hv (product_feasible ht)

open scoped Matrix.Norms.L2Operator

/-- Operator-norm control gives an order bound, with no eigenvalue computation. -/
theorem order_of_norm {E : Matrix ι ι ℂ} {r : ℝ} (hE : E.IsHermitian) (hr : ‖E‖ ≤ r) :
    E ≤ r • (1 : Matrix ι ι ℂ) := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self E hE.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr hr)

/-- One block of Table I. The four error matrices need not be Hermitian
separately. The sum is Hermitian by the exact residual identity. -/
theorem residual_block [Fintype κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (R : Matrix ι κ ℂ) (rot cmp mom res : Matrix ι ι ℂ)
    (h : A + R * Rᴴ - (2.04320 : ℝ) • 1 = rot + cmp + mom + res)
    (hr : ‖rot‖ ≤ 0.000005) (hc : ‖cmp‖ ≤ 0.000004)
    (hm : ‖mom‖ ≤ 0.000001) (hd : ‖res‖ ≤ 0.000001) :
    ((2.04322 : ℝ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have hg := posSemidef_self_mul_conjTranspose R
  have he : (A + R * Rᴴ - (2.04320 : ℝ) • 1).IsHermitian :=
    (hA.add hg.isHermitian).sub (PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 2.04320)).isHermitian
  have hb : ‖A + R * Rᴴ - (2.04320 : ℝ) • 1‖ ≤ 0.00002 := by
    rw [h]
    linarith [norm_add_le rot cmp, norm_add_le (rot + cmp) mom, norm_add_le (rot + cmp + mom) res]
  have ht := sub_le_iff_le_add.mp (order_of_norm he hb)
  rw [← add_smul, show (0.00002 : ℝ) + 2.04320 = 2.04322 by norm_num] at ht
  exact Matrix.le_iff.mp (le_trans (le_add_of_nonneg_right hg.nonneg) ht)

omit [DecidableEq ι] in
/-- Positivity of the averaged candidate from Gram factors. One can
concatenate all 36 factors after embedding each in its character block,
including the basis change in B. No orthogonality is required. -/
theorem averaged_gram_psd {γ : Type*} [Fintype γ] [Fintype κ]
    (F : Matrix ι κ ℂ) (B : Matrix ι ι ℂ) (U : γ → Matrix ι ι ℂ) :
    (((Fintype.card γ : ℝ)⁻¹) •
      ∑ g, U g * (B * (F * Fᴴ) * Bᴴ) * (U g)ᴴ).PosSemidef := by
  apply PosSemidef.smul _ (by positivity : (0 : ℝ) ≤ (Fintype.card γ : ℝ)⁻¹)
  apply posSemidef_sum
  intro i _
  exact ((posSemidef_self_mul_conjTranspose F).mul_mul_conjTranspose_same B).mul_mul_conjTranspose_same (U i)

/-- A scaled identity tensor a positive witness is positive. -/
theorem mean_tensor_psd {C : Matrix α α ℂ} (hC : C.PosSemidef) :
    ((1/5 : ℝ) • (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) C)).PosSemidef := by
  exact (PosSemidef.one.kronecker hC).smul (by norm_num : (0:ℝ) ≤ 1/5)


/-- Propagation of representative upper bounds to the full space.
`p` assigns a representative to each sector. The two exact hypotheses
are a resolution of the identity and the intertwining relation. -/
theorem sector_bound {σ η : Type*} [Fintype σ] (p : σ → η)
    {n : η → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {A : Matrix ι ι ℂ} {c : ℝ}
    (U : (i : σ) → Matrix ι (n (p i)) ℂ)
    (B : (k : η) → Matrix (n k) (n k) ℂ)
    (hI : ∑ i, U i * (U i)ᴴ = (1 : Matrix ι ι ℂ))
    (hA : ∀ i, A * U i = U i * B (p i))
    (hB : ∀ k, (c • (1 : Matrix (n k) (n k) ℂ) - B k).PosSemidef) :
    (c • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have h : ∀ i, ((c • (1 : Matrix ι ι ℂ) - A) * (U i * (U i)ᴴ)).PosSemidef := by
    intro i
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hA i]
    simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using
      (hB (p i)).mul_mul_conjTranspose_same (U i)
  have hh := Matrix.posSemidef_sum Finset.univ (fun i _ => h i)
  rwa [← Finset.mul_sum, hI, Matrix.mul_one] at hh

end
end FiveQubit.Dual

#print axioms FiveQubit.Dual.product_bound
#print axioms FiveQubit.Dual.residual_block
#print axioms FiveQubit.Dual.averaged_gram_psd
#print axioms FiveQubit.Dual.mean_tensor_psd

#print axioms FiveQubit.Dual.sector_bound

