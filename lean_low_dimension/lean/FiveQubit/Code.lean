import FiveQubit.Gates

/-! Character orthogonality for the code realization (Eqs. 9--12).
For a general matrix X on flag, output and environment, sum the
conjugations by 6 phase shifts and 25 Weyl displacements. -/

open Matrix Finset ZMod AddChar
open scoped Matrix ComplexConjugate
noncomputable section

namespace FiveQubit.Code

open FiveQubit.Gates

abbrev Physical := Flag × Site
abbrev Block := Matrix Physical Physical ℂ

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The preimage of the row under an environment shift. -/
def back (q : F) (i : Physical) : Physical :=
  (i.1, (i.2.1, i.2.2 - q))

/-- Product of flag and displacement phases, expressed at the output index. -/
def phase (l : Flag) (q p : F) (i : Physical) : ℂ :=
  stdAddChar (i.1*l) * stdAddChar ((i.2.2 - q + q/2)*p)

def errorGate (l : Flag) (q p : F) : Block :=
  Matrix.of fun i j => if back q i = j then phase l q p i else 0

/-- On each computational basis column the error sends e to e+q
with exponent p(e+q/2), together with the phase on the flag. -/
theorem errorGate_entry (l t : Flag) (q p b e : F) :
    errorGate l q p (t,b,e+q) (t,b,e) =
      stdAddChar (l*t) * stdAddChar (p*(e+q/2)) := by
  simp [errorGate, back, phase, mul_comm]

theorem conjugate_entry (l : Flag) (q p : F) (X : Block) (i j : Physical) :
    (errorGate l q p * X * (errorGate l q p)ᴴ) i j =
    stdAddChar ((i.1-j.1)*l) * stdAddChar ((i.2.2-j.2.2)*p) *
    X (back q i) (back q j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, errorGate, Matrix.of_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [phase, star_mul, star_phase]
  have h1 : stdAddChar ((i.1-j.1)*l) = stdAddChar (i.1*l) * stdAddChar (-(j.1*l)) := by
    rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
  have h2 : stdAddChar ((i.2.2-j.2.2)*p) =
      stdAddChar ((i.2.2-q+q/2)*p) * stdAddChar (-((j.2.2-q+q/2)*p)) := by
    rw [← map_add_eq_mul]
    congr 1
    ring
  rw [h1,h2]
  ring

theorem errorGate_unitary (l : Flag) (q p : F) :
    (errorGate l q p)ᴴ * errorGate l q p = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  have hc := conjugate_entry l q p 1 i j
  rw [Matrix.mul_one, Matrix.one_apply] at hc
  rw [hc, Matrix.one_apply]
  have h : back q i = back q j ↔ i = j := by
    simp [back, Prod.ext_iff]
  simp only [h]
  by_cases h' : i = j
  · subst j
    simp
  · simp [h']

/-- Uniform mixture of all 150 unitary errors. -/
def noise (X : Block) : Block :=
  (150 : ℂ)⁻¹ • ∑ q : F, ∑ l : Flag, ∑ p : F,
    errorGate l q p * X * (errorGate l q p)ᴴ

theorem noise_entry (X : Block) (t s : Flag) (b c e f : F) :
    noise X (t,b,e) (s,c,f) =
      if t=s ∧ e=f then (5:ℂ)⁻¹ * ∑ z : F, X (t,b,z) (t,c,z) else 0 := by
  simp only [noise, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    conjugate_entry, ← Finset.sum_mul, ← Finset.mul_sum, character_sum,
    Nat.cast_ofNat, back]
  by_cases ht : t=s
  · subst s
    by_cases he : e=f
    · subst f
      have h := Equiv.sum_comp (Equiv.subLeft e) (fun z : F => X (t,b,z) (t,c,z))
      change (∑ q : F, X (t,b,e-q) (t,c,e-q)) = _ at h
      simp only [sub_self, ite_true, and_self, h]
      ring
    · simp [he, sub_ne_zero.mpr he]
  · simp [ht, sub_ne_zero.mpr ht]

private theorem kraus_entry (ρ : Matrix Site Site ℂ)
    (u t s : Flag) (z b c : F) :
    (K (u,z) * ρ * (K (u,z))ᴴ) (t,b) (s,c) =
      if t=u then
        if s=u then (L * ρ * Lᴴ) (u,b,z) (u,c,z) else 0
      else 0 := by
  by_cases ht : t=u <;> by_cases hs : s=u <;>
    simp [Matrix.mul_apply, K, ht, hs, Matrix.conjTranspose_apply]

theorem active_entry (ρ : Matrix Site Site ℂ)
    (t s : Flag) (b c : F) :
    activeChannel ρ (t,b) (s,c) =
      if t=s then ∑ z : F, (L * ρ * Lᴴ) (t,b,z) (t,c,z) else 0 := by
  simp only [activeChannel, Matrix.sum_apply, Fintype.sum_prod_type, kraus_entry,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases ht : t=s
  · simp [ht]
  · simp [ht,Ne.symm ht]

/-- Append the maximally mixed state on the lost qudit, retaining the
physical indexing Flag × (F × F) of the code. -/
def appendMixed (B : Matrix Output Output ℂ) : Block :=
  Matrix.of fun i j => if i.2.2 = j.2.2 then
    (5 : ℂ)⁻¹ * B (i.1,i.2.1) (j.1,j.2.1) else 0

/-- Eq. (12), for all complex input matrices. -/
theorem code_identity (ρ : Matrix Site Site ℂ) :
    noise (L * ρ * Lᴴ) = appendMixed (activeChannel ρ) := by
  ext ⟨t,b,e⟩ ⟨s,c,f⟩
  rw [noise_entry, appendMixed, Matrix.of_apply, active_entry]
  by_cases ht : t=s <;> by_cases he : e=f <;> simp [ht,he]

private theorem noise_add_smul (X Y : Block) (a : ℂ) :
    noise (X + a • Y) = noise X + a • noise Y := by
  ext ⟨t,b,e⟩ ⟨s,c,f⟩
  rw [noise_entry, Matrix.add_apply, Matrix.smul_apply, noise_entry, noise_entry]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  split <;> ring

private theorem code_slice (t : Flag) (b c z : F) :
    codeProjection (t,b,z) (t,c,z) = (6:ℂ)⁻¹ * (if b=c then 1 else 0) := by
  have hu : (U t * (U t)ᴴ) (b,z) (c,z) = if b=c then 1 else 0 := by
    rw [U_coisometry, Matrix.one_apply]
    simp
  rw [← hu, codeProjection, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h6 : star (scale 6) * scale 6 = (6 : ℂ)⁻¹ := by simpa using scale_sq 6
  simp only [Matrix.conjTranspose_apply, L, Matrix.of_apply, star_mul]
  rw [← h6]
  ring

theorem noise_projection : noise codeProjection = (6:ℂ)⁻¹ • (1 : Block) := by
  ext ⟨t,b,e⟩ ⟨s,c,f⟩
  rw [noise_entry, Matrix.smul_apply, Matrix.one_apply]
  simp only [code_slice, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    smul_eq_mul, Prod.ext_iff]
  by_cases ht : t=s <;> by_cases hb : b=c <;> by_cases he : e=f <;> norm_num [ht,hb,he]

/-- The full code test, with failed test replaced by the maximally mixed state. -/
def test (X : Block) : Block :=
  noise (codeProjection * X * codeProjection) +
    (Matrix.trace ((1-codeProjection) * X) / 150) • (1:Block)

/-- The decoder of Section S1 on the input to the code test. -/
def decode (X : Block) : Matrix Site Site ℂ :=
  Lᴴ * X * L + (Matrix.trace ((1-codeProjection) * X) / 25) • 1

theorem decode_encode (ρ : Matrix Site Site ℂ) : decode (L * ρ * Lᴴ) = ρ := by
  have h : (1 - codeProjection) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, code_accept, sub_self]
  unfold decode
  rw [← Matrix.mul_assoc (1 - codeProjection), ← Matrix.mul_assoc (1 - codeProjection), h,
    Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, zero_div, zero_smul, add_zero,
    ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ, L_isometry, Matrix.one_mul,
    Matrix.mul_assoc, L_isometry, Matrix.mul_one]

theorem full_test (X : Block) :
    test X = appendMixed (activeChannel (decode X)) := by
  rw [← code_identity, decode, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, noise_add_smul]
  change test X = noise (L * (Lᴴ * X * L) * Lᴴ) +
    (Matrix.trace ((1-codeProjection) * X) / 25) • noise codeProjection
  have hp : L * (Lᴴ * X * L) * Lᴴ = codeProjection * X * codeProjection := by
    unfold codeProjection
    simp only [Matrix.mul_assoc]
  have hc (z : ℂ) : z / 25 * 6⁻¹ = z / 150 := by ring
  rw [noise_projection, smul_smul, hp, hc, test]

end FiveQubit.Code

