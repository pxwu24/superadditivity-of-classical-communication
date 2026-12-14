import FiveQubit.FinalFold
import FiveQubit.Reduction

/-!
# Conditional output states for arbitrarily many uses

The flag string and the retained output string are each put in their own
register. All inputs may be entangled across the uses.
-/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates
open scoped ComplexOrder

variable {n : ℕ}

def zip {X Y : Type} (n : ℕ) : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
  ⟨fun p i => (p.1 i,p.2 i), fun z => (fun i => (z i).1,fun i => (z i).2),
    fun _ => rfl,fun _ => rfl⟩

abbrev InN (n : ℕ) := Fin n → Site
abbrev FlagsN (n : ℕ) := Fin n → Gates.Flag
abbrev RetN (n : ℕ) := Fin n → F

def blockU (t : FlagsN n) := tp (fun i => U (t i))

theorem blockU_iso (t : FlagsN n) : (blockU t)ᴴ * blockU t = 1 := by
  simp only [blockU,tp_adj,tp_mul,U_isometry,tp_one]

def reduced (t : FlagsN n) (A : Matrix (InN n) (InN n) ℂ) :
    Matrix (RetN n) (RetN n) ℂ :=
  ∑ e : RetN n, (blockU t * A * (blockU t)ᴴ).submatrix
    (fun b => zip n (b,e)) (fun b => zip n (b,e))

theorem reduced_trace (t : FlagsN n) (A : Matrix (InN n) (InN n) ℂ) :
    (reduced t A).trace = A.trace := by
  let B := blockU t * A * (blockU t)ᴴ
  have hB : B.trace = A.trace := by
    unfold B
    rw [trace_mul_cycle, blockU_iso, Matrix.one_mul]
  rw [reduced, trace_sum, ← hB]
  change ∑ e : RetN n, ∑ y : RetN n, B (zip n (y,e)) (zip n (y,e)) = ∑ x, B x x
  rw [Finset.sum_comm, ← Equiv.sum_comp (zip n) (fun x => B x x),
    Fintype.sum_prod_type (fun x => B (zip n x) (zip n x))]

def branches (ρ : State (InN n)) (t : FlagsN n) : State (RetN n) where
  mat := reduced t ρ.mat
  psd := posSemidef_sum _ fun e _ =>
    (ρ.psd.mul_mul_conjTranspose_same (blockU t)).submatrix (fun y => zip n (y,e))
  tr_one := by rw [reduced_trace, ρ.tr_one]

theorem nthK_row (t v : FlagsN n) (b e : RetN n) (i : InN n) :
    nthK n K (zip n (v,e)) (zip n (t,b)) i =
      if t=v then (scale 6)^n * blockU v (zip n (b,e)) i else 0 := by
  by_cases h : t=v
  · subst t
    simp only [nthK,tp,Matrix.of_apply,zip,Equiv.coe_fn_mk,K,L,ite_true,
      blockU,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  · rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    simp only [nthK,tp,Matrix.of_apply]
    exact prod_eq_zero (mem_univ j) (by simp [K,zip,hj])

theorem nthK_entry (A : Matrix (InN n) (InN n) ℂ)
    (v t u : FlagsN n) (e b c : RetN n) :
    let W := nthK n K (zip n (v,e))
    (W * A * Wᴴ) (zip n (t,b)) (zip n (u,c)) =
      if t=v then
        if u=v then ((6:ℂ)^n)⁻¹ * (blockU v * A * (blockU v)ᴴ) (zip n (b,e)) (zip n (c,e))
        else 0
      else 0 := by
  dsimp only
  by_cases h : t=v
  · by_cases h' : u=v
    · subst t; subst u
      have hs : star (scale 6 ^ n) * (scale 6 ^ n) = ((6:ℂ)^n)⁻¹ := by
        rw [star_pow, ← mul_pow, scale_sq, inv_pow, Nat.cast_ofNat]
      simp only [ite_true, ← hs, Matrix.mul_apply,Matrix.conjTranspose_apply,nthK_row,
        star_mul,Finset.mul_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    · simp [Matrix.mul_apply,nthK_row,h']
  · simp [Matrix.mul_apply,nthK_row,h]

theorem flagged_uses (ρ : State (InN n)) :
    (State.flagged (branches ρ)).mat =
      ((uses n K kraus_complete ρ).mat).submatrix (zip n) (zip n) := by
  ext ⟨t,b⟩ ⟨u,c⟩
  rw [State.flagged_apply]
  change _ = (∑ z, nthK n K z * ρ.mat * (nthK n K z)ᴴ) (zip n (t,b)) (zip n (u,c))
  rw [← Equiv.sum_comp (zip n) (fun z => nthK n K z * ρ.mat * (nthK n K z)ᴴ),
    Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, nthK_entry, sum_ite_irrel, sum_const_zero, sum_ite_eq,
    mem_univ, ite_true]
  by_cases h : t=u
  · subst t
    simp only [ite_true,branches,reduced,Matrix.sum_apply,Matrix.submatrix_apply,
      Complex.real_smul,Finset.mul_sum,FlagsN,Fintype.card_fun,Fintype.card_fin,
      Gates.Flag,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_inv,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
  · simp [h, Ne.symm h]

theorem entropy_reorder {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (σ : State X) (ρ : State Y)
    (h : σ.mat = ρ.mat.submatrix e e) : σ.entropy = ρ.entropy := by
  have he : σ.mat.charpoly.roots = ρ.mat.charpoly.roots := by
    rw [h]
    exact congrArg _ (Matrix.charpoly_reindex e.symm ρ.mat)
  rw [σ.psd.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.psd.isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hm := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) he
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hm
  exact congrArg Multiset.sum hm

def sN (n : ℕ) : ℝ := sInf (Set.range fun ρ : State (InN n) => avgS (branches ρ))

theorem min_active_n (n : ℕ) :
    minOutput (uses n K kraus_complete) = n * Real.log 6 + sN n := by
  apply shifted_inf (State.mixed _) id Function.surjective_id _ (fun ρ => avgS (branches ρ))
    (fun _ => avgS_nonnegative _) (n * Real.log 6)
  intro ρ
  rw [← entropy_reorder _ _ _ (flagged_uses ρ), State.entropy_flagged]
  have h : Real.log (Fintype.card (FlagsN n)) = n * Real.log 6 := by
    simp only [FlagsN,Fintype.card_fun,Gates.Flag,ZMod.card,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [h]
  rfl

theorem min_eq_n (n : ℕ) :
    minOutput (tensorChannel n) = n * Real.log 6 + sN n := by
  rw [tensor_eq, min_surj _ _ (fold_n_onto n), min_active_n]

end FiveQubit.Fold
