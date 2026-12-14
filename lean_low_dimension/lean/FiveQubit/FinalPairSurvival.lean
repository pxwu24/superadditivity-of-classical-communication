import FiveQubit.FinalPairFlat

/-!
# The surviving-observables rank criterion
P indexes *pairs* of flags. U p and W p are the two splittings written in
the local eigenbases of the surviving observables. The two intertwining
equations below express this choice. A single twist V works for every p.
The flag weights can be arbitrary.
-/

noncomputable section
namespace FiveQubit.Survival
open Matrix Finset
open scoped Matrix ComplexOrder Classical
set_option maxHeartbeats 1700000

variable {P B E I N : Type} [Fintype P] [Fintype B] [Fintype E] [Fintype I] [Fintype N]

theorem rank_support (X : Matrix (P × B × B) N ℂ) (a b : P → B → ℂ)
    (ha : ∀ p, Function.Injective (a p))
    (hs : ∀ p r s n, X (p,r,s) n ≠ 0 → a p r * b p s = 1) :
    X.rank ≤ Fintype.card P * Fintype.card B := by
  have can (p : P) (s : B) : ∃ t : B, ∀ r n, X (p,r,s) n ≠ 0 → r=t := by
    by_cases h : ∃ t n, X (p,t,s) n ≠ 0
    · obtain ⟨t,n,hn⟩ := h
      refine ⟨t, fun r m hm => ha p ?_⟩
      have hz : b p s ≠ 0 := by
        intro h0
        have h1 := hs p t s n hn
        simp [h0] at h1
      exact mul_right_cancel₀ hz ((hs p r s m hm).trans (hs p t s n hn).symm)
    · exact ⟨s, fun r n hn => (h ⟨r,n,hn⟩).elim⟩
  choose f hf using can
  let L : Matrix (P × B × B) (P × B) ℂ := Matrix.of fun z q =>
    if (z.1,z.2.2) = q then if z.2.1 = f z.1 z.2.2 then 1 else 0 else 0
  let R : Matrix (P × B) N ℂ := Matrix.of fun q n => X (q.1,f q.1 q.2,q.2) n
  have hx : X = L * R := by
    ext ⟨p,r,s⟩ n
    simp only [Matrix.mul_apply,L,R,of_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
      mem_univ,ite_true]
    by_cases h : X (p,r,s) n = 0
    · split_ifs with he
      · rw [he]
      · exact h
    · rw [hf p s r n h,ite_eq_left rfl]
  rw [hx]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq
    (Fintype.card_prod _ _))

variable [DecidableEq I] [DecidableEq B] [DecidableEq E]

/-- The conjugate partner V bar(A) V† fixes the twisted coefficient matrix. -/
theorem fixed (V A : Matrix I I ℂ) (hV : Vᴴ * V = 1) (hA : A * Aᴴ = 1) :
    A * Vᵀ * (V * (Aᴴ)ᵀ * Vᴴ)ᵀ = Vᵀ := by
  have he : V * (Aᴴ)ᵀ * Vᴴ * V * Aᵀ = V := by
    rw [Matrix.mul_assoc _ Vᴴ V,hV,Matrix.mul_one,Matrix.mul_assoc,
      ← Matrix.transpose_mul,hA,Matrix.transpose_one,Matrix.mul_one]
  have hh := congrArg Matrix.transpose he
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hh

def diag (a : B → ℂ) : Matrix (B × E) (B × E) ℂ := Matrix.diagonal fun z => a z.1

theorem support (U W : Matrix (B × E) I ℂ) (V A : Matrix I I ℂ)
    (hV : Vᴴ * V = 1) (hA : A * Aᴴ = 1) (a b : B → ℂ)
    (hU : (diag (E := E) a * U) = U * A) (hW : (diag (E := E) b * W) = W * (V * (Aᴴ)ᵀ * Vᴴ))
    (r s : B) (u v : E) (h : (U * Vᵀ * Wᵀ) (r,u) (s,v) ≠ 0) :
    a r * b s = 1 := by
  let C := V * (Aᴴ)ᵀ * Vᴴ
  have he : diag a * (U * Vᵀ * Wᵀ) * (diag b)ᵀ = U * Vᵀ * Wᵀ := by
    calc
      _ = (diag (E := E) a * U) * Vᵀ * ((diag (E := E) b * W))ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * (A * Vᵀ * Cᵀ) * Wᵀ := by
        rw [hU,hW]
        simp only [C,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [show A * Vᵀ * Cᵀ = Vᵀ from fixed V A hV hA]
  have he' := congrArg (fun M : Matrix (B × E) (B × E) ℂ => M (r,u) (s,v)) he
  simp only [diag,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul] at he'
  apply mul_right_cancel₀ h
  rw [one_mul, mul_right_comm]
  exact he'

def columns (U W : P → Matrix (B × E) I ℂ) (V : Matrix I I ℂ) (w : P → ℂ) :
    Matrix (P × B × B) (P × E × E) ℂ := Matrix.of fun z n =>
  if z.1 = n.1 then w z.1 *
    (U z.1 * Vᵀ * (W z.1)ᵀ) (z.2.1,n.2.1) (z.2.2,n.2.2) else 0

theorem rank_bound (U W : P → Matrix (B × E) I ℂ) (V : Matrix I I ℂ)
    (w : P → ℂ) (A : P → Matrix I I ℂ) (hV : Vᴴ * V = 1) (hA : ∀ p, A p * (A p)ᴴ = 1)
    (a b : P → B → ℂ) (ha : ∀ p, Function.Injective (a p))
    (hU : ∀ p, diag (a p) * U p = U p * A p)
    (hW : ∀ p, diag (b p) * W p = W p * (V * ((A p)ᴴ)ᵀ * Vᴴ)) :
    (columns U W V w).rank ≤ Fintype.card P * Fintype.card B := by
  apply rank_support _ a b ha
  rintro p r s ⟨q,u,v⟩ hn
  apply support (U p) (W p) V (A p) hV (hA p) (a p) (b p) (hU p) (hW p) r s u v
  intro hz
  exact hn (by simp [columns,hz])

end FiveQubit.Survival
#print axioms FiveQubit.Survival.rank_bound
