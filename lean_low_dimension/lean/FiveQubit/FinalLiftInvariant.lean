import FiveQubit.FinalLiftWeyl

/-! Common Weyl displacements and the concrete 625 sector projectors. -/
open Matrix Finset ZMod AddChar
noncomputable section
namespace FiveQubit.Final.Weyl
open Gates
open Tensor (W5 H5)
open Sectors (move move_zero move_add weight weight_move phase proj V)

set_option maxRecDepth 2500

private theorem cancel_phases (a b u v s e f : ℂ) (hs : star s * s = 1)
    (ha : a * e = s * u) (hb : b * f = s * v) :
    star e * f * (star a * b) = star u * v := by
  calc
    _ = star (a * e) * (b * f) := by rw [star_mul]; ring
    _ = star s * s * (star u * v) := by rw [ha, hb, star_mul]; ring
    _ = _ := by rw [hs, one_mul]

theorem compressed_cov (t : Flag) (π : Equiv.Perm (Fin 5)) (c p : Site) (i j : H5) :
    star (phase p (weight i)) * phase p (weight j) *
      compressedCycle t π (move c i) (move c j) = compressedCycle t π i j := by
  obtain ⟨d,q,h⟩ := onSym_cov t c p
  rw [cycle_entry,cycle_entry,Finset.mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (scatter d)]
  apply Finset.sum_congr rfl
  intro y _
  have h1 := h (y.1 ∘ π,y.2) i
  rw [outputPhase_perm] at h1
  exact cancel_phases _ _ _ _ _ _ _ (outputPhase_unit d q y) h1 (h y j)

private theorem perm_cov (t : Flag) (π π' : Fin 5 → Fin 5)
    (hl : ∀ i, π' (π i) = i) (hr : ∀ i, π (π' i) = i) (c p : Site) (i j : H5) :
    star (phase p (weight i)) * phase p (weight j) *
      compressedCycle t π (move c i) (move c j) = compressedCycle t π i j :=
  compressed_cov t ⟨π,π',hl,hr⟩ c p i j

theorem direct_cov (t : Flag) (c p : Site) (i j : H5) :
    star (phase p (weight i)) * phase p (weight j) *
      direct t (move c i) (move c j) = direct t i j := by
  have h2 := perm_cov t ![1,0,2,3,4] ![1,0,2,3,4] (by decide) (by decide) c p i j
  have h3 := perm_cov t ![1,2,0,3,4] ![2,0,1,3,4] (by decide) (by decide) c p i j
  have h4 := perm_cov t ![1,2,3,0,4] ![3,0,1,2,4] (by decide) (by decide) c p i j
  have h5 := perm_cov t ![1,2,3,4,0] ![4,0,1,2,3] (by decide) (by decide) c p i j
  simp only [direct, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  rw [← h2, ← h3, ← h4, ← h5]
  ring

abbrev M := Final.momentOperator W5

theorem moment_cov (c p : Site) (i j : H5) :
    star (phase p (weight i)) * phase p (weight j) *
      M (move c i) (move c j) = M i j := by
  simp only [M, moment_direct, Matrix.smul_apply, Complex.real_smul, Matrix.sum_apply]
  rw [mul_left_comm, Finset.mul_sum]
  simp only [direct_cov]

/-- The common displacement on the multiset basis. The scalar phase from
the midpoint convention cancels in characteristic five. -/
def common (c p : Site) : Sectors.Mat := Matrix.of fun i j =>
  if i = move c j then phase p (weight j) else 0

theorem phase_unit (p a : Site) : phase p a * star (phase p a) = 1 := by
  simp only [phase, star_phase, ← map_add_eq_mul, add_neg_cancel, map_zero_eq_one]

theorem common_commutes (c p : Site) : M * common c p = common c p * M := by
  apply Matrix.ext
  intro i j
  have he (k : H5) : i = move c k ↔ move (-c) i = k := by
    constructor
    · rintro rfl; rw [move_add,neg_add_cancel,move_zero]
    · rintro rfl; rw [move_add,add_neg_cancel,move_zero]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => simp only [common, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  conv_rhs => simp only [common, of_apply, he, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, weight_move]
  have h := moment_cov c p (move (-c) i) j
  rw [move_add,add_neg_cancel,move_zero,weight_move] at h
  rw [← h]
  calc
    _ = phase p (weight i) * star (phase p (weight i)) * (M i (move c j) * phase p (weight j)) := by
      rw [phase_unit, one_mul]
    _ = _ := by ring

theorem Fourier_weight (a c : Site) :
    (25 : ℂ) • V a c = ∑ p : Site, star (phase p a) • common c p := by
  apply Matrix.ext
  intro i j
  have hc (p : Site) : star (phase p a) * phase p (weight j) = phase (weight j - a) p := by
    rw [Sectors.phase_symm (weight j - a) p]
    simp only [phase, star_phase, ← map_add_eq_mul, Parity.dot, Prod.fst_sub, Prod.snd_sub]
    congr 1
    ring
  by_cases h : i = move c j
  · simp only [Matrix.smul_apply, Matrix.sum_apply, V, common, of_apply, h, ite_true, smul_eq_mul,
      hc, Sectors.phase_sum, sub_eq_zero]
    split <;> simp
  · simp only [Matrix.smul_apply, Matrix.sum_apply, V, common, of_apply, ite_eq_right h,
      smul_eq_mul, mul_zero, sum_const_zero, ite_self]

theorem weight_commutes (a c : Site) : M * V a c = V a c * M := by
  have h : (25 : ℂ) • (M * V a c) = (25 : ℂ) • (V a c * M) := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, Fourier_weight]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,common_commutes]
  exact smul_right_injective _ (by norm_num : (25 : ℂ) ≠ 0) h

theorem sector_commutes (a b : Site) : M * proj a b = proj a b * M := by
  simp only [proj, Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,weight_commutes]

theorem off_block (a b d e : Site) (h : (a,b) ≠ (d,e)) :
    (proj a b)ᴴ * M * proj d e = 0 := by
  rw [Sectors.proj_star, Matrix.mul_assoc, sector_commutes d e, ← Matrix.mul_assoc,
    Sectors.orthogonal, ite_eq_right h, Matrix.zero_mul]

/-- The literal product of two Weyl matrices in the one-copy basis. -/
def productWeyl (c p : Site) : Matrix Site Site ℂ :=
  T (c.1,p.1) (c.2,p.2)

/-- The fifth tensor power, before compression. -/
def fifth (A : Matrix Site Site ℂ) : Matrix Tensor.Full Tensor.Full ℂ :=
  Matrix.of fun x y => ∏ k, A (x k) (y k)

theorem fifth_entry (c p : Site) (x y : Tensor.Full) :
    fifth (productWeyl c p) x y =
      if x = translate c y then phase p (weight (index y)) else 0 := by
  rw [fifth, of_apply]
  by_cases h : x = translate c y
  · rw [ite_eq_left h, ← amplitude_total c p y]
    subst x
    apply Finset.prod_congr rfl
    intro k _
    change (if y k + c = ((y k).1 + c.1, (y k).2 + c.2)
      then amplitude c p (y k) else (0:ℂ)) = _
    rw [ite_eq_left (show y k + c = ((y k).1 + c.1, (y k).2 + c.2) by rfl)]
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ : ∃ k, x k ≠ translate c y k := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (mem_univ k) ?_
    change (if x k = translate c y k then amplitude c p (y k) else (0:ℂ)) = 0
    exact ite_eq_right hk

theorem fifth_W5 (c p : Site) :
    fifth (productWeyl c p) * W5 = W5 * common c p := by
  apply Matrix.ext
  intro z j
  obtain ⟨x,rfl⟩ := (translate c).surjective z
  simp only [Matrix.mul_apply, fifth_entry, (translate c).injective.eq_iff, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true, common, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', W5_shift]
  by_cases h : index x = j
  · rw [h, mul_comm]
  · have hz : W5 x j = 0 := by
      change Tensor.columns index x j = 0
      simp [Tensor.columns,h]
    rw [hz,mul_zero,zero_mul]

theorem compressed_Weyl (c p : Site) :
    W5ᴴ * fifth (productWeyl c p) * W5 = common c p := by
  rw [Matrix.mul_assoc, fifth_W5, ← Matrix.mul_assoc, Tensor.W5_isometry, Matrix.one_mul]

theorem moment_commutes (c p : Site) :
    M * (W5ᴴ * fifth (productWeyl c p) * W5) =
      (W5ᴴ * fifth (productWeyl c p) * W5) * M := by
  rw [compressed_Weyl, common_commutes]

end FiveQubit.Final.Weyl

#print axioms FiveQubit.Final.Weyl.common_commutes
#print axioms FiveQubit.Final.Weyl.sector_commutes
#print axioms FiveQubit.Final.Weyl.off_block

#print axioms FiveQubit.Final.Weyl.moment_commutes
