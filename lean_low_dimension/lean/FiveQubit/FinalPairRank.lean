import FiveQubit.FinalPair
import FiveQubit.FinalPairFlat

/-! Application of the flat-state lemma to every pair of flags. -/

namespace FiveQubit.FinalPair
open FiveQubit.Geometry FiveQubit.FinalGate
open Matrix ZMod AddChar Finset
open scoped Matrix Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def linear (i j : Flag) (c : F) : K →ₗ[F] K →ₗ[F] F where
  toFun z :=
    { toFun := fun w => inner (dt i j c z) w
      map_add' := by
        intro x y
        simp only [inner,Prod.fst_add,Prod.snd_add]
        ring
      map_smul' := by
        intro a x
        simp only [inner,Prod.smul_fst,Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro w
    change inner (dt i j c (x+y)) w = inner (dt i j c x) w + inner (dt i j c y) w
    simp only [inner,dt,Prod.fst_add,Prod.snd_add]
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro w
    change inner (dt i j c (a • x)) w = a * inner (dt i j c x) w
    simp only [inner,dt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

theorem kernel_test (i j : Flag) (c : F) (z : K) :
    z ∈ (linear i j c).ker ↔ dt i j c z = (0,0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h' (w : K) : inner (dt i j c z) w = 0 := by
      change linear i j c z w = 0
      rw [h]; rfl
    exact Prod.ext (by simpa [inner] using h' (1,0)) (by simpa [inner] using h' (0,1))
  · intro h
    apply LinearMap.ext
    intro w
    change inner (dt i j c z) w = 0
    simp [h,inner]

theorem card_dt : ∀ (i j : Flag) (c : F),
    (univ.filter fun z => dt i j c z = (0,0)).card =
      if c = 2 ∨ c = -2 then 5 else 1 := by decide +kernel

def count (c : F) := if c=2 ∨ c= -2 then 5 else 25

theorem range_size (i j : Flag) (c : F) :
    Fintype.card (linear i j c).range = count c := by
  have h := Flat.sizes (linear i j c)
  have hk : Fintype.card (linear i j c).ker = if c = 2 ∨ c = -2 then 5 else 1 := by
    rw [← card_dt i j c, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (kernel_test i j c))
  have h25 : Fintype.card K = 25 := by simp [Fintype.card_prod, ZMod.card]
  rw [hk,h25] at h
  unfold count
  by_cases hs : c = 2 ∨ c = -2
  · rw [ite_eq_left hs] at h ⊢
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5) h
  · rw [ite_eq_right hs] at h ⊢
    simpa only [Nat.mul_one] using h

theorem conditional_rank (i j : Flag) (c : F) (φ ψ : K → F) :
    ∃ P : Matrix K K ℂ, Pᴴ = P ∧ P * P = P ∧ P.rank = count c ∧
      Flat.rho (linear i j c) φ ψ = (count c : ℂ)⁻¹ • P := by
  let D := linear i j c
  refine ⟨Flat.projection D φ, Flat.hermitian D φ, Flat.idempotent D φ, ?_, ?_⟩
  · rw [Flat.rank, ← range_size i j c,
      Module.card_eq_pow_finrank (K := ZMod 5) (V := (linear i j c).range), ZMod.card]
  · rw [Flat.scaled, range_size]

end
end FiveQubit.FinalPair
#print axioms FiveQubit.FinalPair.conditional_rank
