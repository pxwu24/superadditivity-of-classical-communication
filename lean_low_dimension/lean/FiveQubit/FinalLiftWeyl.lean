import FiveQubit.FinalLiftClass
import FiveQubit.Sectors
import FiveQubit.Covariance

/-! Weyl covariance of the fivefold gates, in normalized multiset coordinates. -/
open Matrix Finset ZMod AddChar
noncomputable section
namespace FiveQubit.Final.Weyl
open Gates
open Tensor (W5 H5 Full label columns fiberN act multiset_power)
open Sectors (move move_zero move_add weight weight_move key phase)

set_option maxRecDepth 2500

def translate (c : Site) : Equiv.Perm Full :=
  Equiv.addRight (fun _ => c)

def scatter (d : Site) : Equiv.Perm Dbl :=
  (Equiv.addRight (fun _ => d.1)).prodCongr (Equiv.addRight (fun _ => d.2))

def index (x : Full) : H5 := key (label 5 x)

private theorem label_shift (n : ℕ) (c : Site) (x : Fin n → Site) :
    label n (fun i => x i + c) = Mean.shift c (label n x) := by
  induction n with
  | zero => exact (Sym.eq_nil_of_card_zero _).symm
  | succ n ih => simp only [label,ih,Mean.shift,Sym.map_cons]

theorem index_shift (c : Site) (x : Full) : index (translate c x) = move c (index x) := by
  change key (label 5 (fun i => x i + c)) = move c (index x)
  rw [label_shift, index, move, Equiv.symm_apply_apply]

theorem move_inj (c : Site) : Function.Injective (move c) := by
  intro i j h
  have he := congrArg (move (-c)) h
  simpa only [move_add, neg_add_cancel, move_zero] using he

theorem fiber_shift (c : Site) (j : H5) : fiberN index (move c j) = fiberN index j := by
  unfold fiberN
  symm
  refine Finset.card_bij (fun x _ => translate c x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, index_shift, (move_inj c).eq_iff] at hx ⊢
    exact hx
  · intro x _ y _ he
    exact (translate c).injective he
  · intro y hy
    obtain ⟨x, rfl⟩ := (translate c).surjective y
    refine ⟨x, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, index_shift, (move_inj c).eq_iff] at hy ⊢
    exact hy

theorem W5_shift (c : Site) (x : Full) (j : H5) :
    W5 (translate c x) (move c j) = W5 x j := by
  change columns index (translate c x) (move c j) = columns index x j
  simp only [columns, of_apply, index_shift, (move_inj c).eq_iff, fiber_shift]

def amplitude (c p x : Site) : ℂ :=
  stdAddChar (Geometry.weyl c.1 p.1 x.1 + Geometry.weyl c.2 p.2 x.2)

theorem amplitude_gate (t : Flag) (c p : Site) :
    ∃ d q : Site, ∀ y x : Site,
      U t (y + d) (x + c) * amplitude c p x = amplitude d q y * U t y x := by
  obtain ⟨i, rfl⟩ : ∃ i : Geometry.Flag, ofFin i = t := ⟨t, rfl⟩
  let u : Site := (c.1, p.1)
  let z : Site := (c.2, 3*p.2)
  let b := Geometry.branchB i u z
  let e := Geometry.branchE i u z
  refine ⟨(b.1,e.1), (b.2,e.2), ?_⟩
  intro y x
  have h := congrArg (fun A : Matrix Site Site ℂ => A (y.1+b.1,y.2+e.1) x) (U_cov i u z)
  have he (r : Site) : (y.1+b.1,y.2+e.1) = (r.1+b.1,r.2+e.1) ↔ y = r := by
    simp [Prod.ext_iff]
  change (U (ofFin i) * Readout.V u z) (y.1+b.1,y.2+e.1) x =
    (T b e * U (ofFin i)) (y.1+b.1,y.2+e.1) x at h
  have hz : 2*z.2 = p.2 := by
    change 2 * (3 * p.2) = p.2
    rw [← mul_assoc,show (2:F)*3 = 1 by decide,one_mul]
  simp only [Matrix.mul_apply, Readout.V, T, of_apply, he, hz, mul_ite, ite_mul, mul_zero,
    zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at h
  exact h

private theorem phase_total (p : Site) (s : Multiset Site) :
    (s.map (phase p)).prod = phase p s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [phase,Parity.dot]
  | @cons x t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih]
    simp only [phase, Parity.dot, Prod.fst_add, Prod.snd_add, ← AddChar.map_add_eq_mul]
    congr 1
    ring

theorem amplitude_total (c p : Site) (x : Full) :
    ∏ k, amplitude c p (x k) = phase p (weight (index x)) := by
  have ha (s : Site) : amplitude c p s = phase p s * phase p (3*c.1,3*c.2) := by
    simp only [amplitude, Geometry.weyl, phase, Parity.dot, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hb : (phase p (3*c.1,3*c.2)) ^ 5 = 1 := by
    have he : ∀ a : F, (5 : ℕ) • a = 0 := by decide
    unfold phase
    rw [← AddChar.map_nsmul_eq_pow, he, map_zero_eq_one]
  simp only [ha,Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hb, mul_one, index, weight, Equiv.symm_apply_apply]
  exact (multiset_power (phase p) 5 x).symm.trans (phase_total p _)

def outputPhase (d q : Site) (y : Dbl) : ℂ :=
  ∏ k, amplitude d q (y.1 k,y.2 k)

theorem outputPhase_unit (d q : Site) (y : Dbl) :
    star (outputPhase d q y) * outputPhase d q y = 1 := by
  simp only [outputPhase, star_prod, ← Finset.prod_mul_distrib, amplitude, star_phase,
    ← AddChar.map_add_eq_mul, neg_add_cancel, map_zero_eq_one, prod_const_one]

theorem outputPhase_perm (d q : Site) (y : Dbl) (π : Equiv.Perm (Fin 5)) :
    outputPhase d q (y.1 ∘ π,y.2) = outputPhase d q y := by
  simp only [outputPhase, amplitude, map_add_eq_mul, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp π fun k => stdAddChar (Geometry.weyl d.1 q.1 (y.1 k))

theorem onSym_cov (t : Flag) (c p : Site) :
    ∃ d q : Site, ∀ (y : Dbl) (j : H5),
      onSym t (scatter d y) (move c j) * phase p (weight j) =
        outputPhase d q y * onSym t y j := by
  obtain ⟨d,q,h⟩ := amplitude_gate t c p
  refine ⟨d,q,?_⟩
  intro y j
  rw [onSym, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (translate c)]
  apply Finset.sum_congr rfl
  intro x _
  rw [W5_shift, mul_right_comm, ← mul_assoc]
  by_cases hx : index x = j
  · rw [← hx, ← amplitude_total]
    congr 1
    simp only [act, of_apply, outputPhase, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    exact h (y.1 k,y.2 k) (x k)
  · have hz : W5 x j = 0 := by
      change columns index x j = 0
      simp [columns,hx]
    rw [hz,mul_zero,mul_zero]

end FiveQubit.Final.Weyl
#print axioms FiveQubit.Final.Weyl.onSym_cov
