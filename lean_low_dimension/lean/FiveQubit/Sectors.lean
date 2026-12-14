import FiveQubit.Mean
import FiveQubit.Parity
import FiveQubit.Result
import FiveQubit.RotationOrbits

/-! Orthogonal resolution on the actual 118755-dimensional symmetric space.
We use the projectors rather than select orbit representatives. Repeated
positions and nontrivial translation stabilizers are handled automatically. -/
noncomputable section
namespace FiveQubit.Sectors
open Matrix Finset ZMod AddChar Gates Tensor Parity
abbrev Mat := Matrix H5 H5 ℂ

def key : Sym Site 5 ≃ H5 := Fintype.equivFinOfCardEq sym5_dim

def move (c : Site) (j : H5) : H5 :=
  key (Mean.shift c (key.symm j))

def weight (j : H5) : Site := Mean.total (key.symm j)

theorem move_zero (j : H5) : move 0 j = j := by
  simp [move, Mean.shift_zero]

theorem move_add (c e : Site) (j : H5) : move c (move e j) = move (c+e) j := by
  simp only [move, Equiv.symm_apply_apply, Mean.shift_shift, add_comm e c]

theorem weight_move (c : Site) (j : H5) : weight (move c j) = weight j := by
  simp only [weight,move,Equiv.symm_apply_apply,Mean.total_shift_five]

/-- Common translation c, restricted to total position a. -/
def V (a c : Site) : Mat := Matrix.of fun i j =>
  if weight j = a then (if i = move c j then 1 else 0) else 0

theorem V_mul (a c d e : Site) :
    V a c * V d e = if a = d then V a (c+e) else 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases h : a=d
  · subst d
    rw [ite_eq_left rfl]
    by_cases hd : weight j = a
    · simp only [V, of_apply, hd, ite_true, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, weight_move, move_add]
    · simp [V,hd]
  · rw [ite_eq_right h]
    by_cases hd : weight j = d
    · simp only [V, of_apply, hd, ite_true, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, weight_move, ite_eq_right (Ne.symm h), Matrix.zero_apply]
    · simp [V,hd]

theorem V_star (a c : Site) : (V a c)ᴴ = V a (-c) := by
  apply Matrix.ext
  intro i j
  have eq : j = move c i ↔ i = move (-c) j := by
    constructor
    · rintro rfl; rw [move_add, neg_add_cancel, move_zero]
    · rintro rfl; rw [move_add, add_neg_cancel, move_zero]
  simp only [conjTranspose_apply,V,of_apply,apply_ite star,star_one,star_zero,eq]
  by_cases h : i = move (-c) j
  · rw [ite_eq_left h,h,weight_move]
  · simp [h]

def phase (b c : Site) := stdAddChar (dot b c)

theorem phase_sum (b : Site) : ∑ c, phase b c = if b = 0 then 25 else 0 := by
  simp only [phase, dot, Fintype.sum_prod_type, map_add_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, character_sum, Nat.cast_ofNat]
  rcases b with ⟨x,y⟩
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> norm_num [hx,hy, Prod.ext_iff]

theorem phase_symm (b c : Site) : phase b c = phase c b := by
  unfold phase dot
  congr 1
  ring

def proj (a b : Site) : Mat := ∑ c, (phase b c / 25) • V a c

theorem proj_star (a b : Site) : (proj a b)ᴴ = proj a b := by
  unfold proj
  rw [Matrix.conjTranspose_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg Site)]
  apply sum_congr rfl
  intro c _
  have h : dot b (-c) = -dot b c := by simp only [dot,Prod.fst_neg,Prod.snd_neg]; ring
  simp [conjTranspose_smul,V_star,phase,star_phase,h]

theorem V_proj (a b d e : Site) :
    V d e * proj a b = if d=a then phase b (-e) • proj a b else 0 := by
  unfold proj
  simp only [Matrix.mul_sum, Matrix.mul_smul, V_mul]
  by_cases h : d=a
  · subst d
    simp only [ite_true, Finset.smul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft e)]
    apply sum_congr rfl
    intro c _
    have hp : phase b (-e) * phase b (e+c) = phase b c := by
      unfold phase
      rw [← map_add_eq_mul]
      congr 1
      simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
      ring
    change _ = phase b (-e) • ((phase b (e+c) / 25) • V a (e+c))
    rw [smul_smul, ← mul_div_assoc, hp]
  · simp [h]

theorem orthogonal (a b d f : Site) :
    proj a b * proj d f = if (a,b) = (d,f) then proj a b else 0 := by
  conv_lhs => lhs; unfold proj
  simp only [Matrix.sum_mul,Matrix.smul_mul,V_proj]
  by_cases h : a=d
  · subst d
    have hp (c : Site) : phase b c / 25 * phase f (-c) = phase (b-f) c / 25 := by
      rw [div_mul_eq_mul_div]
      unfold phase
      rw [← map_add_eq_mul]
      congr 2
      simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub]
      ring
    simp only [ite_true,smul_smul,hp,← Finset.sum_smul,← Finset.sum_div, phase_sum]
    by_cases hbf : b=f
    · subst f; norm_num
    · simp [hbf,sub_ne_zero.mpr hbf]
  · simp [h]

theorem sum_proj (a : Site) : ∑ b, proj a b = V a 0 := by
  unfold proj
  rw [sum_comm]
  simp only [← Finset.sum_smul, ← Finset.sum_div]
  have h (c : Site) : ∑ b, phase b c = if c = 0 then 25 else 0 :=
    (sum_congr rfl (fun b _ => phase_symm b c)).trans (phase_sum c)
  rw [sum_eq_single (0:Site)]
  · rw [h]; norm_num
  · intro c _ hc; simp [h,hc]
  · simp

theorem complete : ∑ a, ∑ b, proj a b = 1 := by
  simp only [sum_proj]
  apply Matrix.ext
  intro i j
  simp [Matrix.sum_apply, V, move_zero, Matrix.one_apply]

theorem resolution : ∑ ν : Site × Site, proj ν.1 ν.2 * (proj ν.1 ν.2)ᴴ = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [proj_star,orthogonal,ite_true]
  exact complete

open RotationOrbits Blocks
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def P (x : Sector) := proj x.1 x.2

/-- A second, more structured route from the two symmetries and the 25
small tests. Each generator must carry the concrete target and projectors
to each other. The projected maps for only the representatives are needed. -/
structure Evidence where
  factors : Factors
  size : Rep → ℕ
  block : (r : Rep) → Block (size r)
  U : (r : Rep) → Matrix H5 (Fin (size r)) ℂ
  left : Mat
  right : Mat

def rotates (A T : Mat) (g : Rotation) : Prop :=
  A * T = T * A ∧ ∀ x, T * P x * Tᴴ = P (act g x)

structure Checks (d : Evidence) : Prop where
  left : rotates (target d.factors) d.left (3,0)
  right : rotates (target d.factors) d.right (0,3)
  covers : ∀ r, d.U r * (d.U r)ᴴ = P (representative r)
  intertwines : ∀ r, target d.factors * d.U r = d.U r * (d.block r).A
  dimension : ∀ r, d.size r ≤ 195
  hermitian : ∀ r, (d.block r).A.IsHermitian
  residual_identity : ∀ r, let b := d.block r
    b.A + b.R * b.Rᴴ - (2.04320 : ℝ) • 1 =
      b.rotation + b.compression + b.moment + (b.residual + b.rounding)
  rotation : ∀ r, ‖(d.block r).rotation‖ ≤ 0.000005
  compression : ∀ r, ‖(d.block r).compression‖ ≤ 0.000004
  moment : ∀ r, ‖(d.block r).moment‖ ≤ 0.000001
  real_part : ∀ r i j, |((d.block r).residual i j).re| ≤ 1 / 2^31
  imag_part : ∀ r i j, |((d.block r).residual i j).im| ≤ 1 / 2^31
  rounding : ∀ r, ‖(d.block r).rounding‖ ≤ (9*195+2*195*4)/2^45

def slack (A : Mat) := (2.04322 : ℝ) • (1:Mat) - A

theorem carry {A T : Mat} {g : Rotation} (h : rotates A T g)
    (x : Sector) (hx : (slack A * P x).PosSemidef) :
    (slack A * P (act g x)).PosSemidef := by
  have ht : slack A * T = T * slack A := by
    simp only [slack, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h.1]
  rw [← h.2 x, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.mul_assoc T]
  exact hx.mul_mul_conjTranspose_same T

theorem certify {d : Evidence} (h : Checks d) : DualInequality := by
  refine ⟨Blocks.witness d.factors, Blocks.witness_psd _, ?_⟩
  let A := target d.factors
  have test (r : Rep) : (slack A * P (representative r)).PosSemidef := by
    let b := d.block r
    have hr := Dual.residual_with_rounding (A := b.residual) (e := b.rounding)
      (by rw [Fintype.card_fin]; exact h.dimension r) (h.real_part r)
      (h.imag_part r) (h.rounding r)
    have hs := Dual.residual_block (h.hermitian r) b.R b.rotation b.compression b.moment
      (b.residual + b.rounding) (h.residual_identity r) (h.rotation r) (h.compression r)
      (h.moment r) hr
    rw [← h.covers, ← Matrix.mul_assoc, slack, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    unfold A
    rw [h.intertwines r]
    simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using
      hs.mul_mul_conjTranspose_same (d.U r)
  have all := generator_transport (P := fun x => (slack A * P x).PosSemidef)
    (carry h.left) (carry h.right) test
  have sum := Matrix.posSemidef_sum Finset.univ (fun i _ => all i)
  have hsum : ∑ x : Sector, P x = 1 := by
    rw [Fintype.sum_prod_type]
    exact complete
  rw [← Finset.mul_sum, hsum, Matrix.mul_one] at sum
  exact sum

theorem result {d : Evidence} (h : Checks d) : FiveQubit.Result :=
  main_implication (certify h)

end FiveQubit.Sectors

#print axioms FiveQubit.Sectors.result

#print axioms FiveQubit.Sectors.orthogonal
#print axioms FiveQubit.Sectors.resolution
