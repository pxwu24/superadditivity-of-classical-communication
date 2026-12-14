import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Field.ZMod

open Matrix Finset ZMod AddChar
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
namespace FiveQubit.Gates

/-! The six flags, quadratic Fourier gates and code isometry, Eqs. (4)--(9).
Positions and momenta are elements of the prime field.  The standard
additive character takes x to exp(2 π i x / 5). -/

abbrev F := ZMod 5
abbrev Site := F × F
abbrev Flag := ZMod 6

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- One numbering of the flags, as used for the phase-error register. -/
def coordinates (t : Flag) : Site :=
  if t = 0 then (1, 0) else if t = 1 then (2, 2) else
  if t = 2 then (2, -2) else if t = 3 then (-2, 2) else
  if t = 4 then (-2, -2) else (-1, 0)

theorem flags_exact : ∀ a b : F,
    a ^ 2 - 2 * b ^ 2 = 1 ↔ ∃ t : Flag, coordinates t = (a,b) := by
  decide +kernel

theorem flags_distinct : ∀ s t : Flag, coordinates s = coordinates t → s = t := by
  decide +kernel

private theorem flag_property : ∀ t : Flag, (coordinates t).2 = 0 →
    (coordinates t).1 ≠ 0 := by
  decide +kernel

theorem star_phase {N : ℕ} [NeZero N] (x : ZMod N) :
    star (stdAddChar x) = stdAddChar (-x) := by
  change conj (toCircle x : ℂ) = (toCircle (-x) : ℂ)
  rw [map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem character_sum {N : ℕ} [NeZero N] (u : ZMod N) :
    ∑ j, stdAddChar (u * j) = if u = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

theorem affine_sum (u v : F) :
    ∑ j, stdAddChar (u * j + v) = (if u = 0 then (5 : ℂ) else 0) * stdAddChar v := by
  simp only [map_add_eq_mul, ← Finset.sum_mul, character_sum, Nat.cast_ofNat]

def scale (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

theorem scale_sq (n : ℕ) : star (scale n) * scale n = (n : ℂ)⁻¹ := by
  have h : (↑(Real.sqrt (n : ℝ)) : ℂ) ^ 2 = n := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  simp only [scale, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, h]

def exponent (a b j x : F) : F :=
  (2 * j * x - a * (j ^ 2 + x ^ 2)) / (2 * b)

/-- The precise matrix of Eq. (5), with row j and column x. -/
def gate (t : Flag) : Matrix F F ℂ :=
  Matrix.of fun j x =>
    if (coordinates t).2 = 0 then
      if j = (coordinates t).1 * x then 1 else 0
    else scale 5 * stdAddChar (exponent (coordinates t).1 (coordinates t).2 j x)

private theorem exponent_difference (a b j x y : F) :
    -exponent a b j x + exponent a b j y =
    (2 * (y - x) / (2 * b)) * j + (a * (x ^ 2 - y ^ 2)) / (2 * b) := by
  unfold exponent
  simp only [div_eq_mul_inv]
  ring

private theorem summand (a b j x y : F) :
    star (scale 5 * stdAddChar (exponent a b j x)) *
      (scale 5 * stdAddChar (exponent a b j y)) =
    (5 : ℂ)⁻¹ * stdAddChar ((2 * (y - x) / (2 * b)) * j +
        (a * (x ^ 2 - y ^ 2)) / (2 * b)) := by
  rw [star_mul, star_phase, ← exponent_difference, map_add_eq_mul]
  have h : star (scale 5) * scale 5 = (5 : ℂ)⁻¹ := by
    simpa using scale_sq 5
  rw [← h]
  ring

theorem gate_isometry (t : Flag) : (gate t)ᴴ * gate t = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hb : (coordinates t).2 = 0
  · have ha := flag_property t hb
    simp only [Matrix.conjTranspose_apply, gate, Matrix.of_apply, ite_eq_left hb,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ite_true, mul_right_inj' ha]
  · simp only [Matrix.conjTranspose_apply, gate, Matrix.of_apply, ite_eq_right hb, summand]
    rw [← Finset.mul_sum, affine_sum]
    by_cases h : x = y
    · subst y
      norm_num
    · have h2 : (2 : F) ≠ 0 := by decide
      have hn : 2 * (y - x) / (2 * (coordinates t).2) ≠ 0 :=
        div_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr (Ne.symm h))) (mul_ne_zero h2 hb)
      rw [ite_eq_right hn, ite_eq_right h, zero_mul, mul_zero]

theorem gate_coisometry (t : Flag) : gate t * (gate t)ᴴ = 1 :=
  mul_eq_one_comm.mp (gate_isometry t)

/-- Equation (6) and its inverse. -/
def mix : Site ≃ Site where
  toFun x := (2 * x.1 - x.2, x.2 - x.1)
  invFun y := (y.1 + y.2, y.1 + 2 * y.2)
  left_inv x := by ext <;> dsimp <;> ring
  right_inv x := by ext <;> dsimp <;> ring

/-- Apply the flag gate to the second coordinate, then permute the outputs. -/
def U (t : Flag) : Matrix Site Site ℂ :=
  Matrix.of fun y x => if (mix.symm y).1 = x.1 then gate t (mix.symm y).2 x.2 else 0

theorem U_column (t : Flag) (x y : Site) :
    (∑ r : Site, star (U t r x) * U t r y) = if x = y then 1 else 0 := by
  rw [← Equiv.sum_comp mix (fun r => star (U t r x) * U t r y), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [U, Matrix.of_apply, Equiv.symm_apply_apply, apply_ite star, star_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, ite_true]
  by_cases h : x.1 = y.1
  · simp only [ite_eq_left h]
    have hm := congrArg (fun M : Matrix F F ℂ => M x.2 y.2) (gate_isometry t)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Prod.ext_iff, h, true_and] using hm
  · simp [h, Prod.ext_iff]

theorem U_isometry (t : Flag) : (U t)ᴴ * U t = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact U_column t x y

theorem U_coisometry (t : Flag) : U t * (U t)ᴴ = 1 :=
  mul_eq_one_comm.mp (U_isometry t)

/-- Equation (9) written in the flag and position basis. -/
def L : Matrix (Flag × Site) Site ℂ :=
  Matrix.of fun a x => scale 6 * U a.1 a.2 x

theorem L_isometry : Lᴴ * L = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have h (t : Flag) (z : Site) :
      star (scale 6 * U t z x) * (scale 6 * U t z y) =
      (6 : ℂ)⁻¹ * (star (U t z x) * U t z y) := by
    have h6 : star (scale 6) * scale 6 = (6 : ℂ)⁻¹ := by simpa using scale_sq 6
    rw [star_mul, ← h6]
    ring
  simp only [Matrix.conjTranspose_apply, L, Matrix.of_apply, h, ← Finset.mul_sum,
    U_column, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  split <;> norm_num

def codeProjection := L * Lᴴ

theorem codeProjection_hermitian : codeProjectionᴴ = codeProjection := by
  simp [codeProjection]

theorem codeProjection_idempotent : codeProjection * codeProjection = codeProjection := by
  unfold codeProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Lᴴ) L, L_isometry, Matrix.one_mul]

theorem code_accept : codeProjection * L = L := by
  unfold codeProjection
  rw [Matrix.mul_assoc, L_isometry, Matrix.mul_one]

/-- The first 25 computational levels in lexicographic order. -/
def slot (x : Site) : Fin 32 :=
  ⟨5 * x.1.val + x.2.val, by
    have hx : x.1.val < 5 := x.1.val_lt
    have hy : x.2.val < 5 := x.2.val_lt
    omega⟩

theorem slot_injective : ∀ x y : Site, slot x = slot y → x = y := by
  decide +kernel

def embed : Matrix (Fin 32) Site ℂ :=
  Matrix.of fun j x => if j = slot x then 1 else 0

theorem embed_isometry : embedᴴ * embed = 1 := by
  ext x y
  have hinj : slot x = slot y ↔ x = y := ⟨slot_injective x y, congrArg slot⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    embed, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, hinj]

def ground : Matrix Site Site ℂ :=
  Matrix.of fun i j => if i = (0,0) ∧ j = (0,0) then 1 else 0

theorem ground_trace : ground.trace = 1 := by
  simp [ground, Matrix.trace, Matrix.diag_apply]

def encode (ρ : Matrix Site Site ℂ) : Matrix (Fin 32) (Fin 32) ℂ := embed * ρ * embedᴴ

/-- The exact reset in Eq. (8). -/
def reset (ρ : Matrix (Fin 32) (Fin 32) ℂ) : Matrix Site Site ℂ :=
  embedᴴ * ρ * embed + Matrix.trace ((1 - embed * embedᴴ) * ρ) • ground

theorem reset_encode (ρ : Matrix Site Site ℂ) : reset (encode ρ) = ρ := by
  have h : (1 - embed * embedᴴ) * embed = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, embed_isometry, Matrix.mul_one, Matrix.one_mul, sub_self]
  unfold reset encode
  rw [← Matrix.mul_assoc (1 - embed * embedᴴ), ← Matrix.mul_assoc (1 - embed * embedᴴ), h,
    Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, zero_smul, add_zero,
    ← Matrix.mul_assoc embedᴴ, ← Matrix.mul_assoc embedᴴ, embed_isometry,
    Matrix.mul_assoc _ embedᴴ, embed_isometry, Matrix.one_mul, Matrix.mul_one]

theorem reset_trace (ρ : Matrix (Fin 32) (Fin 32) ℂ) : (reset ρ).trace = ρ.trace := by
  unfold reset
  rw [Matrix.trace_add, Matrix.trace_smul, ground_trace, smul_eq_mul, mul_one,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_cycle, add_sub_cancel]

abbrev Output := Flag × F
abbrev Env := Flag × F

/-- Duplicate the flag into the environment, then trace out the environment. -/
def K (z : Env) : Matrix Output Site ℂ :=
  Matrix.of fun y x => if y.1 = z.1 then L (z.1, (y.2,z.2)) x else 0

def activeChannel (ρ : Matrix Site Site ℂ) : Matrix Output Output ℂ :=
  ∑ z : Env, K z * ρ * (K z)ᴴ

def channel (ρ : Matrix (Fin 32) (Fin 32) ℂ) := activeChannel (reset ρ)

theorem channel_encode (ρ : Matrix Site Site ℂ) :
    channel (encode ρ) = activeChannel ρ := by rw [channel, reset_encode]

theorem kraus_complete : ∑ z : Env, (K z)ᴴ * K z = 1 := by
  rw [← L_isometry]
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, K, Matrix.of_apply, apply_ite star, star_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem activeChannel_trace (ρ : Matrix Site Site ℂ) : (activeChannel ρ).trace = ρ.trace := by
  unfold activeChannel
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (K _) ρ]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, kraus_complete, Matrix.one_mul]

theorem channel_trace (ρ : Matrix (Fin 32) (Fin 32) ℂ) : (channel ρ).trace = ρ.trace := by
  rw [channel, activeChannel_trace, reset_trace]

/-- The coefficient matrix of the specified two-use input, Eq. (15). -/
def message (m n : F) : Matrix Site Site ℂ :=
  Matrix.of fun u v =>
    (25 : ℂ)⁻¹ * stdAddChar (u.1 * v.2 + 2 * u.2 * v.1 + n * u.1 - m * v.2)

private theorem message_product (m n r h j k u v : F) :
    star (message m n (r,h) (j,k)) * message m n (r,h) (u,v) =
    ((25 : ℂ)⁻¹ * 25⁻¹ * stdAddChar (m * (k - v))) *
      (stdAddChar ((v - k) * r) * stdAddChar ((2 * (u - j)) * h)) := by
  simp only [message, Matrix.of_apply, star_mul, star_inv₀, star_ofNat, star_phase]
  have hphase : -(r * k + 2 * h * j + n * r - m * k) +
      (r * v + 2 * h * u + n * r - m * v) =
      m * (k - v) + ((v - k) * r + 2 * (u - j) * h) := by ring
  rw [mul_assoc ((25 : ℂ)⁻¹ * 25⁻¹), ← map_add_eq_mul, ← map_add_eq_mul, ← hphase, map_add_eq_mul]
  ring

theorem message_maximally_entangled (m n : F) :
    (message m n)ᴴ * message m n = (25 : ℂ)⁻¹ • (1 : Matrix Site Site ℂ) := by
  ext ⟨j,k⟩ ⟨u,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, message_product, ← Finset.mul_sum,
    ← Finset.sum_mul, character_sum]
  by_cases h₁ : j = u
  · subst u
    by_cases h₂ : k = v
    · subst v
      norm_num
    · have hn := sub_ne_zero.mpr (Ne.symm h₂)
      simp [hn,h₂]
  · have h2 : (2 : F) ≠ 0 := by decide
    have hn : 2 * (u - j) ≠ 0 := mul_ne_zero h2 (sub_ne_zero.mpr (Ne.symm h₁))
    simp [hn,h₁]

theorem ground_psd : ground.PosSemidef := by
  have h : ground = Matrix.diagonal (fun i : Site => if i = (0,0) then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [ground]
    · have hn : ¬(i = (0,0) ∧ j = (0,0)) := fun h => hij (h.1.trans h.2.symm)
      rw [Matrix.diagonal_apply_ne _ hij]
      exact ite_eq_right hn
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro i
  split <;> simp

theorem reset_psd (ρ : Matrix (Fin 32) (Fin 32) ℂ) (hρ : ρ.PosSemidef) :
    (reset ρ).PosSemidef := by
  let B : Matrix (Fin 32) (Fin 32) ℂ := 1 - embed * embedᴴ
  have hB : Bᴴ * B = B := by
    dsimp [B]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc embed embedᴴ,
      embed_isometry, Matrix.mul_one, sub_self, Matrix.zero_mul, sub_zero]
  have ht := (hρ.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.trace_mul_cycle, hB] at ht
  exact (hρ.conjTranspose_mul_mul_same embed).add (ground_psd.smul ht)

theorem activeChannel_psd (ρ : Matrix Site Site ℂ) (hρ : ρ.PosSemidef) :
    (activeChannel ρ).PosSemidef :=
  posSemidef_sum _ (fun i _ => hρ.mul_mul_conjTranspose_same (K i))

theorem channel_psd (ρ : Matrix (Fin 32) (Fin 32) ℂ) (hρ : ρ.PosSemidef) :
    (channel ρ).PosSemidef := activeChannel_psd _ (reset_psd ρ hρ)
