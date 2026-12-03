module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace QECC.Construction
open MvPolynomial Finset MeasureTheory
open scoped BigOperators

/-- Treat matrix entries and their conjugates as separate polynomial indeterminates. -/
abbrev EntryVar (A I D : Type*) := A × I × D × D × Bool

section FormalEntries
variable {A I D R : Type*} [Fintype A] [Fintype I] [Fintype D]
  [CommSemiring R] [Nontrivial R]
local notation "P" => MvPolynomial (EntryVar A I D) R

/-- The (u,v) entry of the averaged product Q_ai† Q_aj, for averaging factor w. -/
noncomputable def compressedEntry (w : R) (i j : I) (u v : D) : P :=
  C w * ∑ a : A, ∑ l : D, X (a,i,l,u,true) * X (a,j,l,v,false)

omit [Fintype I] in
theorem compressed_entry_degree (w : R) (i j : I) (u v : D) :
    (compressedEntry (A := A) w i j u v).totalDegree ≤ 2 := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le; intro a _
  apply totalDegree_finsetSum_le; intro l _
  exact (totalDegree_mul ..).trans (by simp)

/-- When b(i,j,u,v) = W_ij conjugate(x_u) x_v off the diagonal and zero on the
diagonal, this is x† T_W x. The coefficients can themselves be functions of x,W. -/
noncomputable def rayleighEntries (w : R) (b : I → I → D → D → R) : P :=
  ∑ i, ∑ j, ∑ u, ∑ v, C (b i j u v) * compressedEntry w i j u v

theorem rayleigh_degree (w : R) (b : I → I → D → D → R) :
    (rayleighEntries (A := A) w b).totalDegree ≤ 2 := by
  unfold rayleighEntries
  iterate 4 (apply totalDegree_finsetSum_le; intro _ _)
  exact (totalDegree_mul ..).trans (by simpa using compressed_entry_degree (A := A) w _ _ _ _)

/-- The even test polynomial of the paper with freely specified scalar
coefficients (in the paper a_j = θ^(2j)/(2j)!). -/
noncomputable def haarTest (m : ℕ) (w : R) (a : ℕ → R) (b : I → I → D → D → R) : P :=
  ∑ j ∈ range (16*m+1), C (a j) * (rayleighEntries w b)^(2*j)

theorem haar_test_degree (m : ℕ) (w : R) (a : ℕ → R) (b : I → I → D → D → R) :
    (haarTest (A := A) m w a b).totalDegree ≤ 64*m := by
  apply totalDegree_finsetSum_le
  intro j hj
  have hj' := mem_range.mp hj
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_pow ..).trans
  apply (Nat.mul_le_mul_left _ (rayleigh_degree (A := A) w b)).trans
  omega

/-- The trace penalty uses Tr(A_ij) Tr(A_ji) = |Tr(A_ij)|² on the actual
conjugate-paired inputs. The coefficient t vanishes on the diagonal. -/
noncomputable def tracePenalty (w : R) (t : I → I → R) : P :=
  ∑ i, ∑ j, C (t i j) *
    ((∑ u : D, compressedEntry w i j u u) * (∑ u : D, compressedEntry w j i u u))

theorem trace_penalty_degree (w : R) (t : I → I → R) :
    (tracePenalty (A := A) (D := D) w t).totalDegree ≤ 4 := by
  unfold tracePenalty
  iterate 2 (apply totalDegree_finsetSum_le; intro _ _)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add (b := 2) (d := 2) <;>
    exact totalDegree_finsetSum_le fun i _ ↦ compressed_entry_degree _ _ _ _ _
end FormalEntries

variable {Ω σ : Type*} [MeasurableSpace Ω]

/-- Coefficientwise integration, which is valid even though expectation is
only linear. -/
noncomputable def integrateCoefficients (μ : Measure Ω) (p : MvPolynomial σ (Ω → ℂ)) :
    MvPolynomial σ ℂ := ∑ d ∈ p.support, monomial d (∫ ω, p.coeff d ω ∂μ)

theorem integrated_degree (μ : Measure Ω) (p : MvPolynomial σ (Ω → ℂ)) :
    (integrateCoefficients μ p).totalDegree ≤ p.totalDegree :=
  totalDegree_finsetSum_le fun _ hd ↦ (totalDegree_monomial_le ..).trans (le_totalDegree hd)

theorem integral_evaluation (μ : Measure Ω) (p : MvPolynomial σ (Ω → ℂ)) (values : σ → ℂ)
    (hi : ∀ d ∈ p.support, Integrable (p.coeff d) μ) :
    eval values (integrateCoefficients μ p) =
    ∫ ω, p.eval₂ (Pi.evalRingHom (fun _ : Ω ↦ ℂ) ω) values ∂μ := by
  simp only [integrateCoefficients, map_sum, eval_monomial, eval₂_eq, Pi.evalRingHom_apply]
  rw [MeasureTheory.integral_finsetSum _ (fun d hd ↦
    (hi d hd).mul_const (∏ i ∈ d.support, values i ^ d i))]
  simp only [MeasureTheory.integral_mul_const, Finsupp.prod]

/-- Total degree of the combined objective in all Q entries and conjugates,
after integration over the auxiliary coordinates. -/
theorem objective_degree {A I D : Type*} [Fintype A] [Fintype I] [Fintype D] [Nonempty Ω]
    (μ : Measure Ω) (m : ℕ) (hm : 1 ≤ m) (w : Ω → ℂ) (a : ℕ → Ω → ℂ)
    (b : I → I → D → D → Ω → ℂ) (scale w' : ℂ) (penalty : I → I → ℂ) :
    (C scale * integrateCoefficients μ (haarTest (A := A) m w a b) +
     tracePenalty (A := A) (D := D) w' penalty).totalDegree ≤ 64*m := by
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_mul ..).trans
    simpa using (integrated_degree μ _).trans (haar_test_degree (A := A) m w a b)
  · exact (trace_penalty_degree (A := A) (D := D) w' penalty).trans (by omega)

/-- Replacing every matrix entry (or conjugate entry) by an affine function
of the entries of a single gate cannot increase the total degree of H. -/
theorem affine_substitution_degree {σ τ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (p.eval₂ C f).totalDegree ≤ p.totalDegree := by
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hd)
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))

/-- When all other gates are fixed, a circuit factors as L G R. Its entries
therefore depend affinely on a chosen variable gate G with affine entries. -/
theorem circuit_one_gate_degree {d σ : Type*} [Fintype d]
    (L R : Matrix d d ℂ) (G : Matrix d d (MvPolynomial σ ℂ))
    (hG : ∀ u v, (G u v).totalDegree ≤ 1) (u v : d) :
    (((L.map (C : ℂ →+* MvPolynomial σ ℂ)) * G *
      (R.map (C : ℂ →+* MvPolynomial σ ℂ)) : Matrix d d (MvPolynomial σ ℂ)) u v).totalDegree ≤ 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, add_zero]
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simpa using hG i j)

end QECC.Construction
