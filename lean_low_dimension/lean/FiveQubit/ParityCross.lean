import FiveQubit.ParityBlock

/-! # Off-diagonal displacement blocks vanish

A witness constant on the mean coordinate preserves each displacement
sector after partial transposition. No rotational invariance, positivity or
isometry hypothesis is required. -/

namespace FiveQubit.Parity
noncomputable section
open Gates FiveQubit.Dual Matrix Finset ZMod AddChar

variable {W I J : Type}

private def shift (c : Site) : Space W ≃ Space W where
  toFun x := (x.1+c, x.2.1+c, x.2.2)
  invFun x := (x.1-c, x.2.1-c, x.2.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem shift_sector (a b : Site) (P : Matrix W I ℂ) (x : Space W) (i : I)
    (c : Site) :
    sector a b P (shift c x) i = stdAddChar (dot b c) * sector a b P x i := by
  rcases x with ⟨r,s,u⟩
  have hd : dot b (r+c) = dot b r + dot b c := by
    unfold dot
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  have he : s+c = r+c-a ↔ s = r-a := by
    rw [show r+c-a = r-a+c by ring, add_left_inj]
  simp only [sector, Matrix.of_apply, omega, shift, Equiv.coe_fn_mk, he, hd, map_add_eq_mul]
  split_ifs <;> ring

private theorem shift_pt (C : Matrix (Site × W) (Site × W) ℂ)
    (x y : Space W) (c : Site) :
    pt (witness C) (shift c x) (shift c y) = pt (witness C) x y := by
  rcases x with ⟨r,s,u⟩
  rcases y with ⟨p,q,v⟩
  have he : 3*(p+c+(s+c)) = 3*(r+c+(q+c)) ↔ 3*(p+s) = 3*(r+q) := by
    rw [show 3*(p+c+(s+c)) = 3*(p+s)+6*c by ring,
        show 3*(r+c+(q+c)) = 3*(r+q)+6*c by ring, add_left_inj]
  simp only [pt, Matrix.of_apply, witness, Matrix.submatrix_apply, withMean, convertCoords,
    coord, shift, Equiv.coe_fn_mk, he, add_sub_add_right_eq_sub]

private theorem support_pt (C : Matrix (Site × W) (Site × W) ℂ)
    (x y : Space W) (h : pt (witness C) x y ≠ 0) : x.1-x.2.1 = y.1-y.2.1 := by
  rcases x with ⟨r,s,u⟩
  rcases y with ⟨p,q,v⟩
  simp only [pt, Matrix.of_apply, witness, Matrix.submatrix_apply, withMean, convertCoords,
    coord, Equiv.coe_fn_mk] at h
  have hh : 3*(p+s) = 3*(r+q) := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hp : p+s = r+q := by
    have he := congrArg (fun z : Site => 2*z) hh
    simpa only [← mul_assoc, show (2 : Site)*3 = 1 by decide, one_mul] using he
  change r - s = p - q
  linear_combination -hp

private theorem support_sector {a b : Site} {P : Matrix W I ℂ} {x : Space W} {i : I}
    (h : sector a b P x i ≠ 0) : x.1-x.2.1 = a := by
  have he : x.2.1 = x.1-a := by
    by_contra hn
    exact h (by simp [sector, omega, hn])
  rw [he]
  ring

variable [Fintype W]

private theorem frequency_cancel (b b' : Site) (f : Space W → Space W → ℂ)
    (h : ∀ x y c, f (shift c x) (shift c y) =
      (star (stdAddChar (dot b c)) * stdAddChar (dot b' c)) * f x y)
    (hb : b ≠ b') : (∑ x, ∑ y, f x y) = 0 := by
  by_contra hne
  apply hb
  have he (c : Site) : dot b c = dot b' c := by
    have hsum : (star (stdAddChar (dot b c)) * stdAddChar (dot b' c)) *
          (∑ x, ∑ y, f x y) = 1 * (∑ x, ∑ y, f x y) := by
      simp only [Finset.mul_sum, ← h, one_mul]
      have hy (x : Space W) : ∑ y, f x (shift c y) = ∑ y, f x y :=
        Equiv.sum_comp (shift c) (f x)
      simp only [hy]
      exact Equiv.sum_comp (shift c) (fun x => ∑ y, f x y)
    have hc := mul_right_cancel₀ hne hsum
    rw [star_phase, ← map_add_eq_mul, ← map_zero_eq_one (stdAddChar (N:=5))] at hc
    have hzero := injective_stdAddChar hc
    exact (neg_add_eq_zero.mp hzero)
  apply Prod.ext
  · simpa [dot] using he (1,0)
  · simpa [dot] using he (0,1)

/-- Distinct (a,b)-sectors have zero cross blocks for every unaveraged C. -/
theorem cross_block {a b a' b' : Site} (h : (a,b) ≠ (a',b'))
    (C : Matrix (Site × W) (Site × W) ℂ) (P : Matrix W I ℂ) (P' : Matrix W J ℂ) :
    (sector a b P)ᴴ * pt (witness C) * sector a' b' P' = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, sum_mul]
  rw [sum_comm]
  by_cases ha : a = a'
  · have hb : b ≠ b' := fun e => h (Prod.ext ha e)
    refine frequency_cancel b b' _ ?_ hb
    intro x y c
    rw [shift_sector, shift_sector, shift_pt, star_mul]
    ring
  · apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    by_cases hx : sector a b P x i = 0
    · rw [hx, star_zero, zero_mul, zero_mul]
    by_cases hy : sector a' b' P' y j = 0
    · rw [hy, mul_zero]
    by_cases hz : pt (witness C) x y = 0
    · rw [hz, mul_zero, zero_mul]
    exact (ha ((support_sector hx).symm.trans
      ((support_pt C x y hz).trans (support_sector hy)))).elim

end
end FiveQubit.Parity

#print axioms FiveQubit.Parity.cross_block

