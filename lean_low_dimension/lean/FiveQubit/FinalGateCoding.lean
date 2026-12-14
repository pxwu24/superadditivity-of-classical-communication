import FiveQubit.One
import FiveQubit.Geometry

/-! ## The finite-blocklength random coding argument
Directions may depend on an arbitrary finite classical flag record. The codebook,
the transmitted message and the flag record are drawn uniformly. Ambiguities
are counted as errors even if the chosen decoder happens to guess correctly. -/

noncomputable section
namespace FiveQubit.FinalGate.Coding
open Finset Geometry

variable {N : ℕ}
abbrev Word (N : ℕ) := Fin N → K
abbrev Record (N : ℕ) := Fin N → Direction

def symbols (d : Record N) (w : Word N) (t : Fin N) := read (gen (d t)) (w t)

/-- Each length-N output sequence has exactly 5^N preimages. -/
def fiber (d : Record N) (s : Fin N → F) :
    (Fin N → F) ≃ {w : Word N // symbols d w = s} where
  toFun a := ⟨fun i => param (d i) (s i) (a i),funext fun i => read_param _ _ _⟩
  invFun w i := free (d i) (w.val i)
  left_inv a := funext fun i => free_param _ _ _
  right_inv w := by
    apply Subtype.ext
    funext i
    change param (d i) (s i) (free (d i) (w.val i)) = w.val i
    rw [← congrFun w.property i]
    exact param_inv _ _

theorem hit (d : Record N) (s : Fin N → F) :
    mean (fun w : Word N => if symbols d w = s then (1:ℝ) else 0) = (5^N : ℝ)⁻¹ := by
  rw [mean,← sum_filter,sum_const,← Fintype.card_subtype,← Fintype.card_congr (fiber d s)]
  simp only [Word,K,F,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card,
    nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  have h : (5:ℝ)^N ≠ 0 := by positivity
  rw [mul_inv, mul_assoc,inv_mul_cancel₀ h,mul_one]

private theorem mean_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  simp only [mean, ← mul_sum]
  rw [sum_comm,mul_left_comm]

private theorem mean_sum {A B : Type} [Fintype A] (s : Finset B) (f : A → B → ℝ) :
    mean (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, mean (fun a => f a b) := by
  simp only [mean, ← mul_sum]
  rw [sum_comm]

variable {M D : Type} [Fintype M] [DecidableEq M]

abbrev Code (N : ℕ) (M : Type) := M → Word N

def collide (d : Record N) (i j : M) (C : Code N M) : ℝ :=
  if symbols d (C j) = symbols d (C i) then 1 else 0

/-- Adding a fresh uniformly distributed word at j preserves the codebook law.
It leaves the transmitted word at i fixed when i ≠ j. -/
theorem collision (d : Record N) {i j : M} (h : i ≠ j) :
    mean (collide d i j) = (5^N : ℝ)⁻¹ := by
  let shift (v : Word N) := Equiv.addRight (fun k : M => if k=j then v else 0)
  let f (v : Word N) (C : Code N M) := collide d i j (shift v C)
  have hv (v : Word N) : mean (f v) = mean (collide d i j) := by
    unfold mean
    rw [Equiv.sum_comp (shift v) (collide d i j)]
  have hc (C : Code N M) : mean (fun v => f v C) = (5^N : ℝ)⁻¹ := by
    rw [← hit d (symbols d (C i))]
    unfold mean
    rw [← Equiv.sum_comp (Equiv.addLeft (C j)) (fun v => if symbols d v = symbols d (C i)
      then (1:ℝ) else 0)]
    congr 1
    apply sum_congr rfl
    intro v _
    have hj : shift v C j = C j + v := by simp [shift]
    have hi : shift v C i = C i := by simp [shift,h]
    change (if symbols d (shift v C j) = symbols d (shift v C i) then (1:ℝ) else 0) =
           (if symbols d (C j + v) = symbols d (C i) then 1 else 0)
    rw [hj,hi]
  have H := mean_comm f
  simp only [hv,hc,mean_const] at H
  exact H

def ambiguity (C : Code N M) (i : M) (d : Record N) : ℝ :=
  if ∃ j, i ≠ j ∧ symbols d (C j) = symbols d (C i) then 1 else 0

theorem union_bound (i : M) (d : Record N) :
    mean (fun C => ambiguity C i d) ≤ (Fintype.card M - 1 : ℕ) * (5^N : ℝ)⁻¹ := by
  have nonneg (C : Code N M) (j : M) : 0 ≤ collide d i j C := by
    unfold collide
    split <;> norm_num
  have bound (C : Code N M) : ambiguity C i d ≤ ∑ j ∈ univ.erase i, collide d i j C := by
    unfold ambiguity
    split
    · next he =>
      obtain ⟨j,hj,hc⟩ := he
      have t := single_le_sum (f := fun k => collide d i k C)
        (fun k _ => nonneg C k) (mem_erase.mpr ⟨Ne.symm hj,mem_univ j⟩)
      simpa only [collide, hc, ite_true] using t
    · exact sum_nonneg fun j _ => nonneg C j
  refine (mean_mono bound).trans_eq ?_
  rw [mean_sum (univ.erase i) (fun C j => collide d i j C)]
  rw [sum_congr rfl (g := fun _ => (5^N : ℝ)⁻¹)
       (fun j hj => collision d (Ne.symm (mem_erase.mp hj).1))]
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ]

variable [Nonempty M] [Fintype D] [Nonempty D]

def error (directions : D → Record N) (C : Code N M) : ℝ :=
  mean (fun i => mean (fun r => ambiguity C i (directions r)))

theorem expected_error (directions : D → Record N) :
    mean (error (M := M) directions) ≤ (Fintype.card M - 1 : ℕ) * (5^N : ℝ)⁻¹ := by
  unfold error
  rw [mean_comm (fun C i => mean (fun r => ambiguity C i (directions r)))]
  refine (mean_mono (g := fun _ => (Fintype.card M - 1 : ℕ) * (5^N : ℝ)⁻¹) ?_).trans_eq
      (mean_const _)
  intro i
  rw [mean_comm (fun C r => ambiguity C i (directions r))]
  exact (mean_mono (fun r => union_bound i (directions r))).trans_eq (mean_const _)

theorem good_code (directions : D → Record N) :
    ∃ C : Code N M, error directions C ≤ (Fintype.card M - 1 : ℕ) * (5^N : ℝ)⁻¹ := by
  obtain ⟨C,_,h⟩ := exists_min_image univ (error (M := M) directions) univ_nonempty
  refine ⟨C, ?_⟩
  have b := mean_mono (fun x => h x (mem_univ x))
  rw [mean_const] at b
  exact b.trans (expected_error directions)

end FiveQubit.FinalGate.Coding
