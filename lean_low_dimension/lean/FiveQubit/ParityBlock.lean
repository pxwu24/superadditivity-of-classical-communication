import FiveQubit.Parity

/-! # Sector contraction as the true adjoint block
This calculation keeps both factors of 1/5 and the 25-dimensional mean
register. The coordinate W is the four-copy relative space. -/

namespace FiveQubit.Parity
noncomputable section
open Gates FiveQubit.Dual Matrix Finset ZMod
open scoped ComplexOrder

variable {W I : Type}

abbrev Space (W : Type) := Site × (Site × W)

/-- Change the first two coordinates to their mean and difference. -/
def convertCoords (W : Type) : Space W ≃ Space W where
  toFun p := ((coord (p.1,p.2.1)).1, (coord (p.1,p.2.1)).2, p.2.2)
  invFun p := ((coord.symm (p.1,p.2.1)).1, (coord.symm (p.1,p.2.1)).2, p.2.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Include the sector basis in the bipartite space as Ω ⊗ P. -/
def sector (a b : Site) (P : Matrix W I ℂ) : Matrix (Space W) I ℂ :=
  Matrix.of fun p i => omega a b (p.1,p.2.1) * P p.2.2 i

def paired (A : Matrix Site Site ℂ) (X : Matrix W W ℂ) : Matrix (Site × W) (Site × W) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * X i.2 j.2

/-- Include a relative matrix by tensoring it with the scaled mean identity. -/
def withMean (C : Matrix (Site × W) (Site × W) ℂ) : Matrix (Space W) (Space W) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then C p.2 q.2 / 5 else 0

def witness (C : Matrix (Site × W) (Site × W) ℂ) : Matrix (Space W) (Space W) ℂ :=
  (withMean C).submatrix (convertCoords W) (convertCoords W)

variable [Fintype W] [Fintype I]

omit [Fintype W] in
theorem sector_J (a b : Site) (P : Matrix W I ℂ) (X : Matrix I I ℂ) :
    J (sector a b P) X = witness (paired (L a b) (P * X * Pᴴ)) := by
  apply Matrix.ext
  rintro ⟨r,x,u⟩ ⟨s,y,v⟩
  have he := pt_omega a b (r,x) (s,y)
  simp only [pt, projector, Matrix.of_apply, vecMulVec_apply, Pi.star_apply] at he
  simp only [J, pt, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sector,
    star_mul, witness, Matrix.submatrix_apply, withMean, convertCoords, Equiv.coe_fn_mk, paired]
  rw [show (if (coord (r,x)).1 = (coord (s,y)).1 then
      L a b (coord (r,x)).2 (coord (s,y)).2 * (∑ k, (∑ j, P u j * X j k) * star (P v k)) / 5
      else 0) = omega a b (s,x) * star (omega a b (r,y)) *
      (∑ k, (∑ j, P u j * X j k) * star (P v k)) by
    rw [he, ite_mul, zero_mul]
    split_ifs <;> ring]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

private theorem trace_coords (A B : Matrix (Space W) (Space W) ℂ) :
    (A.submatrix (convertCoords W) (convertCoords W) *
      B.submatrix (convertCoords W) (convertCoords W)).trace = (A * B).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  let f := fun x y => A x y * B y x
  have h (x : Space W) : (∑ y, f x (convertCoords W y)) = ∑ y, f x y :=
    Equiv.sum_comp (convertCoords W) (f x)
  change (∑ x, ∑ y, f (convertCoords W x) (convertCoords W y)) = ∑ x, ∑ y, f x y
  simp only [h]
  exact Equiv.sum_comp (convertCoords W) (fun x => ∑ y, f x y)

private theorem trace_mean (A B : Matrix (Site × W) (Site × W) ℂ) :
    (withMean A * withMean B).trace = (A * B).trace := by
  have split (f : Space W → ℂ) : ∑ p, f p = ∑ i, ∑ u, f (i,u) := Fintype.sum_prod_type f
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, split, withMean, Matrix.of_apply]
  have h (r : Site) (u : Site × W) :
      (∑ s : Site, ∑ v : Site × W, (if r = s then A u v / 5 else 0) *
        (if s = r then B v u / 5 else 0)) = ∑ v, A u v * B v u / 25 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [sum_eq_single r]
    · simp only [eq_self, ite_true]; ring
    · intro s _ hs
      rw [ite_eq_right hs, mul_zero]
    · simp
  simp only [h, ← Finset.sum_div, sum_const, card_univ, nsmul_eq_mul]
  norm_num [Site, F, ZMod.card]

private theorem trace_relative (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ)
    (Y : Matrix W W ℂ) :
    (C * paired (L a b) Y).trace = (kernel a b C * Y).trace := by
  have split (f : Site × W → ℂ) : ∑ p, f p = ∑ i, ∑ u, f (i,u) := Fintype.sum_prod_type f
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, split, paired, kernel, Matrix.of_apply,
    sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro v _
  have he : star (L a b i j) = L a b j i :=
    congrArg (fun M : Matrix Site Site ℂ => M j i) (hermitian a b)
  rw [he]
  ring

/-- The dimension factor of 25 cancels exactly against the two factors of
one fifth. No isometry assumption is needed for this algebraic identity. -/
theorem adj_block (a b : Site) (C : Matrix (Site × W) (Site × W) ℂ) (P : Matrix W I ℂ) :
    adj (sector a b P) (witness C) = contract a b C P := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [adj_trace, sector_J]
  unfold witness contract
  rw [trace_coords, trace_mean, trace_relative, Matrix.trace_mul_cycle' (kernel a b C) (P*X) Pᴴ]
  simp only [Matrix.mul_assoc]

/-- Positivity of C suffices for the lifted witness in physical coordinates. -/
theorem witness_psd {C : Matrix (Site × W) (Site × W) ℂ} (hC : C.PosSemidef) :
    (witness C).PosSemidef := by
  have h : withMean C = (1/5 : ℝ) •
      (Matrix.kroneckerMap (· * ·) (1 : Matrix Site Site ℂ) C) := by
    apply Matrix.ext
    intro i j
    simp only [withMean, Matrix.of_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul]
    push_cast
    split_ifs <;> ring
  unfold witness
  rw [h]
  exact (mean_tensor_psd hC).submatrix _

theorem omega_norm (a b : Site) :
    (∑ r, ∑ s, star (omega a b (r,s)) * omega a b (r,s)) = 1 := by
  have h (r : Site) :
      (∑ s, star (omega a b (r,s)) * omega a b (r,s)) = 1/25 := by
    rw [sum_eq_single (r-a)]
    · simp only [omega, eq_self, ite_true, star_div₀, star_phase, star_ofNat]
      have hm : stdAddChar (-dot b r) * stdAddChar (dot b r) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rw [div_mul_div_comm, hm]
      norm_num
    · intro s _ hs
      simp [omega, hs]
    · simp
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  norm_num [Site, F, ZMod.card]

omit [Fintype I] in
theorem sector_isometry [DecidableEq I] (a b : Site) (P : Matrix W I ℂ) (hP : Pᴴ * P = 1) :
    (sector a b P)ᴴ * sector a b P = 1 := by
  have split (f : Space W → ℂ) : ∑ p, f p = ∑ r, ∑ s, ∑ u, f (r,s,u) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ => Fintype.sum_prod_type _
  apply Matrix.ext
  intro i j
  conv_rhs => rw [← hP, ← one_mul ((Pᴴ * P) i j), ← omega_norm a b]
  simp only [Matrix.mul_apply, split, Matrix.conjTranspose_apply, sector, Matrix.of_apply,
    star_mul, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  ring

end
end FiveQubit.Parity

#print axioms FiveQubit.Parity.pt_omega
#print axioms FiveQubit.Parity.adj_block
#print axioms FiveQubit.Parity.contract_contraction
#print axioms FiveQubit.Parity.witness_psd
#print axioms FiveQubit.Parity.sector_isometry

