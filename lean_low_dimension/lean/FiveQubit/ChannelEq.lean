import FiveQubit.Code
import FiveQubit.Flagged
import FiveQubit.One
import FiveQubit.Pair

/-!
# Kraus expansions of the one-use and two-use channels

The joint input in the second identity is an arbitrary state on the
active tensor square. No separability assumption is made.
-/
open Matrix Finset
open scoped Kronecker
noncomputable section

namespace FiveQubit
open Gates

private lemma scaled_rows {X Y Z : Type} [Fintype X] (ρ : Matrix X X ℂ)
    (A : Matrix Y X ℂ) (B : Matrix Z X ℂ) (a b : Y) (c d : Z) (r : ℂ)
    (ha : ∀ i, A a i = r * B c i) (hb : ∀ i, A b i = r * B d i) :
    (A * ρ * Aᴴ) a b = (star r * r) * (B * ρ * Bᴴ) c d := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ha, hb, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- On the active subspace the two definitions of the output matrix coincide. -/
theorem active_eq (ρ : State Site) :
    (State.flagged (single ρ)).mat = activeChannel ρ.mat := by
  ext ⟨t,b⟩ ⟨u,c⟩
  rw [State.flagged_apply, Code.active_entry]
  by_cases h : t=u
  · simp only [h, ite_true, single, State.keep, State.encode, Matrix.sum_apply,
      Matrix.submatrix_apply, Complex.real_smul, Finset.mul_sum, ZMod.card,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    apply sum_congr rfl
    intro z _
    rw [scaled_rows ρ.mat L (U u) (u,b,z) (u,c,z) (b,z) (c,z) (scale 6)
      (fun _ => rfl) (fun _ => rfl), scale_sq]
  · simp [h]

theorem channel_eq (ρ : State (Fin 32)) :
    (State.flagged (one ρ)).mat = Gates.channel ρ.mat := active_eq (restrict32 ρ)

namespace Gates

/-- Output reshuffle from flags-first order to use-by-use order. -/
def packOutput : ((Flag × Flag) × Site) ≃ (Output × Output) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def Kpair (v : Flag × Flag) (e : Site) :=
  K (v.1,e.1) ⊗ₖ K (v.2,e.2)

private lemma Kpair_row (v t : Flag × Flag) (e b : Site) (i : Joint) :
    Kpair v e (packOutput (t,b)) i =
      if t=v then (scale 6 * scale 6) * U₂ v (reorder (b,e)) i else 0 := by
  rcases t with ⟨t,u⟩
  rcases v with ⟨v,w⟩
  by_cases h : t=v <;> by_cases h' : u=w <;>
    simp [Kpair, packOutput, K, L, U₂, reorder, h, h', Matrix.kroneckerMap_apply]
  ring

private lemma Kpair_entry (ρ : Matrix Joint Joint ℂ) (v t u : Flag × Flag)
    (e b c : Site) :
    (Kpair v e * ρ * (Kpair v e)ᴴ) (packOutput (t,b)) (packOutput (u,c)) =
      if t=v then
        if u=v then (36 : ℂ)⁻¹ * (U₂ v * ρ * (U₂ v)ᴴ) (reorder (b,e)) (reorder (c,e))
        else 0
      else 0 := by
  by_cases h : t=v
  · by_cases h' : u=v
    · subst t; subst u
      have hs : star (scale 6 * scale 6) * (scale 6 * scale 6) = (36 : ℂ)⁻¹ := by
        rw [star_mul, show star (scale 6) * star (scale 6) * (scale 6 * scale 6) =
          (star (scale 6) * scale 6)^2 by ring, scale_sq]
        norm_num
      simp only [ite_true, ← hs]
      exact scaled_rows ρ _ _ _ _ _ _ _ (fun i => by simp [Kpair_row])
        (fun i => by simp [Kpair_row])
    · simp [Matrix.mul_apply, Kpair_row, h']
  · simp [Matrix.mul_apply, Kpair_row, h]

/-- Two independent uses, with the output factors still in use-by-use order. -/
def pairChannel (ρ : Matrix Joint Joint ℂ) : Matrix (Output × Output) (Output × Output) ℂ :=
  ∑ z : Env, ∑ w : Env, (K z ⊗ₖ K w) * ρ * (K z ⊗ₖ K w)ᴴ

private lemma pairChannel_expansion (ρ : Matrix Joint Joint ℂ) :
    pairChannel ρ = ∑ v : Flag × Flag, ∑ e : Site, Kpair v e * ρ * (Kpair v e)ᴴ := by
  simp only [pairChannel, Fintype.sum_prod_type, Kpair]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem pair_channel_eq (ρ : State Joint) :
    (State.flagged (pair ρ)).mat =
      (pairChannel ρ.mat).submatrix packOutput packOutput := by
  ext ⟨t,b⟩ ⟨u,c⟩
  rw [State.flagged_apply, pairChannel_expansion]
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Kpair_entry,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : t=u
  · subst u
    simp only [ite_true, pair, branch, Matrix.sum_apply, Matrix.submatrix_apply,
      Complex.real_smul, Finset.mul_sum, Fintype.card_prod, ZMod.card]
    norm_num
  · simp [h, Ne.symm h]

end Gates
end FiveQubit
