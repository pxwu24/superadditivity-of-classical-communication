import FiveQubit.Tensor
import FiveQubit.Gates
import Mathlib.Data.Sym.Card

/-!
# Normalized multiset coordinates

The embedding assigns to each multiset a column supported on its
ordered realizations, with constant amplitude given by the inverse
square root of their number. No enumeration of the large basis is needed.
-/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Tensor

open FiveQubit.Gates

variable {I : Type} {n m : ℕ}

/-- Forget the ordering of the tensor factors. -/
def label : (n : ℕ) → (Fin n → I) → Sym I n
  | 0, _ => Sym.nil
  | k+1, u => Sym.cons (u 0) (label k (fun i => u i.succ))

theorem label_surjective (n : ℕ) : Function.Surjective (label (I := I) n) := by
  induction n with
  | zero =>
    intro a
    exact ⟨Fin.elim0, (Sym.eq_nil_of_card_zero a).symm⟩
  | succ k ih =>
    intro a
    obtain ⟨i,b,rfl⟩ := Sym.exists_eq_cons_of_succ a
    obtain ⟨u,rfl⟩ := ih b
    exact ⟨Fin.cons i u, by simp only [label, Fin.cons_zero, Fin.cons_succ]⟩

/-- The product of a vector's entries depends only on the multiset. -/
theorem multiset_power (x : I → ℂ) (n : ℕ) (u : Fin n → I) :
    (((label n u : Sym I n) : Multiset I).map x).prod = power n x u := by
  induction n with
  | zero => simp [label, power]
  | succ k ih =>
    simp only [label, Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons, ih]
    unfold power
    rw [Fin.prod_univ_succ]

variable {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z]

def fiberN (q : Y → Z) (z : Z) := (univ.filter fun y => q y = z).card

def columns (q : Y → Z) : Matrix Y Z ℂ :=
  Matrix.of fun y z => if q y = z then scale (fiberN q z) else 0

omit [Fintype Z] in
theorem fiber_pos {q : Y → Z} (hq : Function.Surjective q) (z : Z) : 0 < fiberN q z := by
  obtain ⟨y,rfl⟩ := hq z
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem columns_isometry {q : Y → Z} (hq : Function.Surjective q) :
    (columns q)ᴴ * columns q = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have hn : (fiberN q i : ℂ) ≠ 0 := by exact_mod_cast (fiber_pos hq i).ne'
    simp only [ite_true]
    calc
      _ = ∑ y : Y, if q y = i then (fiberN q i : ℂ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : q y = i <;> simp [columns, hy]
        exact scale_sq _
      _ = 1 := by
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hn
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro y _
    simp only [columns, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h' : q y = i
    · rw [ite_eq_right (show q y ≠ j from h' ▸ h), mul_zero]
    · rw [ite_eq_right h', star_zero, zero_mul]

theorem columns_range {q : Y → Z} (hq : Function.Surjective q) (f : Z → ℂ) :
    ∃ v, columns q *ᵥ v = fun y => f (q y) := by
  refine ⟨fun z => (scale (fiberN q z))⁻¹ * f z, ?_⟩
  funext y
  have hpos := fiber_pos hq (q y)
  have hs : scale (fiberN q (q y)) ≠ 0 := by unfold scale; positivity
  simp only [Matrix.mulVec, dotProduct, columns, Matrix.of_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  exact mul_inv_cancel_left₀ hs _

variable [Fintype I]

def symEmbed (e : Sym I n ≃ Fin m) : Matrix (Fin n → I) (Fin m) ℂ :=
  columns (e ∘ label n)

theorem symEmbed_isometry (e : Sym I n ≃ Fin m) :
    (symEmbed e)ᴴ * symEmbed e = 1 :=
  columns_isometry (e.surjective.comp (label_surjective n))

theorem symEmbed_range (e : Sym I n ≃ Fin m) (x : I → ℂ) :
    ∃ v, symEmbed e *ᵥ v = power n x := by
  let f := fun r : Fin m => ((e.symm r : Multiset I).map x).prod
  obtain ⟨v,hv⟩ := columns_range (e.surjective.comp (label_surjective n)) f
  refine ⟨v,hv.trans ?_⟩
  funext u
  simp only [Function.comp_apply, f, Equiv.symm_apply_apply, multiset_power]

theorem sym5_dim : Fintype.card (Sym Site 5) = 118755 := by
  rw [Sym.card_sym_eq_choose]
  simp only [Site, F, Fintype.card_prod, ZMod.card]
  decide

theorem sym4_dim : Fintype.card (Sym Site 4) = 20475 := by
  rw [Sym.card_sym_eq_choose]
  simp only [Site, F, Fintype.card_prod, ZMod.card]
  decide

def W5 := symEmbed (Fintype.equivFinOfCardEq sym5_dim)
def W4 := symEmbed (Fintype.equivFinOfCardEq sym4_dim)

theorem W5_isometry : W5ᴴ * W5 = 1 := symEmbed_isometry _
theorem W4_isometry : W4ᴴ * W4 = 1 := symEmbed_isometry _
theorem W5_range (x : Site → ℂ) : ∃ v, W5 *ᵥ v = power 5 x := symEmbed_range _ x

end FiveQubit.Tensor
#print axioms FiveQubit.Tensor.W5_isometry
#print axioms FiveQubit.Tensor.W4_isometry
#print axioms FiveQubit.Tensor.W5_range

