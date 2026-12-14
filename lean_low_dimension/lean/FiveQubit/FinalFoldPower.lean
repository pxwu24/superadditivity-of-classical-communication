import FiveQubit.FinalFoldChannels

/-!
# Arbitrarily many uses of the revised channel
All tensor products here act on unrestricted input density matrices.
The active input space has a common isometric section for both extensions.
-/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates

variable {X Y Z I : Type} {n : ℕ}

def tp (M : Fin n → Matrix Y X ℂ) : Matrix (Fin n → Y) (Fin n → X) ℂ :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

theorem tp_mul [Fintype Y] (A : Fin n → Matrix Z Y ℂ) (B : Fin n → Matrix Y X ℂ) :
    tp A * tp B = tp (fun i => A i * B i) := by
  ext z x
  simp only [tp, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i : Fin n => fun y : Y => A i (z i) y * B i y (x i))]
  exact sum_congr rfl (fun _ _ => prod_mul_distrib.symm)

theorem tp_adj (M : Fin n → Matrix Y X ℂ) :
    (tp M)ᴴ = tp (fun i => (M i)ᴴ) := by
  ext x y
  simp only [tp, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

theorem tp_one [DecidableEq X] (n : ℕ) :
    tp (fun _ : Fin n => (1 : Matrix X X ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tp]
  · rw [Matrix.one_apply, ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

def nthK (n : ℕ) (T : I → Matrix Y X ℂ) (z : Fin n → I) :=
  tp (fun i => T (z i))

variable [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I]

theorem nth_complete (n : ℕ) (T : I → Matrix Y X ℂ) (hc : ∑ i, (T i)ᴴ * T i = 1) :
    ∑ z, (nthK n T z)ᴴ * nthK n T z = 1 := by
  simp only [nthK, tp_adj, tp_mul]
  rw [← tp_one, ← hc]
  ext x y
  simp only [Matrix.sum_apply,tp, Matrix.of_apply]
  exact (Fintype.prod_sum
    (fun i : Fin n => fun z : I => ((T z)ᴴ * T z) (x i) (y i))).symm

def uses (n : ℕ) (T : I → Matrix Y X ℂ) (hc : ∑ i, (T i)ᴴ * T i = 1) :=
  applyK (nthK n T) (nth_complete n T hc)

theorem uses_onto [DecidableEq Y] [DecidableEq I]
    (n : ℕ) (T : I → Matrix Y X ℂ) (hc : ∑ i, (T i)ᴴ * T i = 1)
    {B : Matrix X Y ℂ} (hb : Bᴴ * B = 1) (j : I)
    (ht : ∀ i, T i * B = if i=j then 1 else 0) :
    Function.Surjective (uses n T hc) := by
  let D := tp (fun _ : Fin n => B)
  have hd : Dᴴ * D = 1 := by
    unfold D
    rw [tp_adj,tp_mul]
    simp only [hb,tp_one]
  have hu (z : Fin n → I) : nthK n T z * D = if z = (fun _ => j) then 1 else 0 := by
    unfold D nthK
    rw [tp_mul]
    by_cases h : z = (fun _ => j)
    · subst z; simp only [ht,ite_true,tp_one]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      change z i ≠ j at hi
      ext x y
      simp only [tp,Matrix.of_apply, Matrix.zero_apply]
      exact prod_eq_zero (mem_univ i) (by simp [ht,hi])
  intro ρ
  exact ⟨ρ.encode D hd, inverse_of_kraus (nth_complete n T hc) hd (fun _ => j) hu ρ⟩

end FiveQubit.Fold
