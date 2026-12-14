import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Multiplicities on the five-point simplex
A reduction valid simultaneously for every function vanishing at zero.
This allows entropy and all moments to use the same two support values.
-/

namespace FiveQubit.Counts

private theorem sum_at_value {s : Finset (Fin 5)} {p : Fin 5 → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, p i = x) (f : ℝ → ℝ) :
    ∑ i ∈ s, f (p i) = (s.card : ℝ) * f x := by
  calc
    ∑ i ∈ s, f (p i) = ∑ _i ∈ s, f x :=
      Finset.sum_congr rfl (fun i hi => congrArg f (h i hi))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Classify spectra having no strictly increasing triple of positive entries.
If the spectrum is flat on a proper support, the smaller value may be zero.
If all five entries agree, we split the support into one and four positions. -/
theorem two_values {p : Fin 5 → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (ht : ¬∃ i j k, 0 < p i ∧ p i < p j ∧ p j < p k) :
    ∃ (n m : ℕ) (x y : ℝ), 0 < n ∧ 0 < m ∧ n + m ≤ 5 ∧ 0 ≤ x ∧ x ≤ y ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → ∑ i, f (p i) = (n:ℝ)*f x + (m:ℝ)*f y := by
  let S := Finset.univ.filter (fun i => 0 < p i)
  have mem (i) : i ∈ S ↔ 0 < p i := by simp [S]
  have hs : S.Nonempty := by
    by_contra h
    have hz (i) : p i = 0 := le_antisymm
      (le_of_not_gt fun hpos => h ⟨i,(mem i).mpr hpos⟩) (hp i)
    simp [hz] at h1
  have size : S.card ≤ 5 := by simpa using S.card_le_univ
  have restrict (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (p i) = ∑ i ∈ S, f (p i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro i _ hi
    have hz := le_antisymm (le_of_not_gt fun hpos => hi ((mem i).mpr hpos)) (hp i)
    rw [hz,hf]
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S p hs
  let A := S.filter (fun i => p i < p j)
  let B := S.filter (fun i => ¬ p i < p j)
  by_cases ha : A.Nonempty
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨his,hij⟩ := Finset.mem_filter.mp hi
    have hb : B.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,lt_irrefl _⟩⟩
    have count : A.card + B.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun i => p i < p j)
    have eqA : ∀ k ∈ A, p k = p i := by
      intro k hk
      obtain ⟨hks,hkj⟩ := Finset.mem_filter.mp hk
      exact le_antisymm
        (le_of_not_gt fun hik => ht ⟨i,k,j,(mem i).mp his,hik,hkj⟩)
        (le_of_not_gt fun hki => ht ⟨k,i,j,(mem k).mp hks,hki,hij⟩)
    have eqB : ∀ k ∈ B, p k = p j := by
      intro k hk
      obtain ⟨hks,hkj⟩ := Finset.mem_filter.mp hk
      exact le_antisymm (hmax k hks) (le_of_not_gt hkj)
    refine ⟨A.card,B.card,p i,p j, Finset.card_pos.mpr ⟨i,hi⟩,
      Finset.card_pos.mpr hb, count.le.trans size, hp i, hij.le, ?_⟩
    intro f hf
    rw [restrict f hf, ← sum_at_value eqA f, ← sum_at_value eqB f]
    exact (Finset.sum_filter_add_sum_filter_not S (fun i => p i < p j)
      (fun i => f (p i))).symm
  · have eqS : ∀ k ∈ S, p k = p j := by
      intro k hk
      exact le_antisymm (hmax k hk)
        (le_of_not_gt fun hkj => ha ⟨k, Finset.mem_filter.mpr ⟨hk,hkj⟩⟩)
    by_cases hfull : S.card = 5
    · refine ⟨1,4,p j,p j, by decide, by decide, by decide,hp j,le_rfl,?_⟩
      intro f hf
      rw [restrict f hf, sum_at_value eqS f, ← add_mul, ← Nat.cast_add, hfull]
    · refine ⟨1,S.card,0,p j,by decide,Finset.card_pos.mpr hs,by omega,le_rfl,hp j,?_⟩
      intro f hf
      rw [restrict f hf, sum_at_value eqS f, hf, mul_zero, zero_add]

end FiveQubit.Counts

#print axioms FiveQubit.Counts.two_values

