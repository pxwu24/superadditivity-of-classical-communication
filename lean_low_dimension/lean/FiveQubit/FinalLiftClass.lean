import FiveQubit.FinalLift

/-!
# Why one representative per conjugacy class suffices

Normalized multiset columns are unchanged by permuting their input
coordinates. This shows that all conjugate retained-slot permutations
have exactly the same compression, including off-diagonal entries.
-/

open Matrix Finset
noncomputable section
namespace FiveQubit.Final

set_option maxRecDepth 3000

open FiveQubit.Gates
open FiveQubit.Tensor (label W5 symEmbed columns Full H5 act branch)

private theorem label_sum (n : ℕ) (x : Fin n → Site) :
    ((label n x : Sym Site n) : Multiset Site) = ∑ i : Fin n, ({x i} : Multiset Site) := by
  induction n with
  | zero => simp [label]
  | succ n ih =>
    rw [label, Sym.coe_cons, ih, Fin.sum_univ_succ]
    simp

theorem symmetric_row (u : Full) (p : Equiv.Perm (Fin 5)) (j : H5) :
    W5 (u ∘ p) j = W5 u j := by
  have h : label 5 (u ∘ p) = label 5 u := by
    apply Subtype.ext
    change ((label 5 (u ∘ p) : Sym Site 5) : Multiset Site) = (label 5 u : Multiset Site)
    rw [label_sum, label_sum]
    exact Equiv.sum_comp p fun i => ({u i} : Multiset Site)
  simp only [W5, symEmbed, columns, of_apply, Function.comp_apply, h]

abbrev Dbl := (Fin 5 → F) × (Fin 5 → F)

def simul (p : Equiv.Perm (Fin 5)) : Equiv.Perm Dbl :=
  let e := p.symm.arrowCongr (Equiv.refl F)
  e.prodCongr e

def onSym (t : Flag) : Matrix Dbl H5 ℂ := act (U t) * W5

theorem simultaneous (p : Equiv.Perm (Fin 5)) (t : Flag) (y : Dbl) (j : H5) :
    onSym t (simul p y) j = onSym t y j := by
  let e : Equiv.Perm Full := p.symm.arrowCongr (Equiv.refl Site)
  rw [onSym, Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro u _
  change act (U t) (y.1 ∘ p, y.2 ∘ p) (u ∘ p) * W5 (u ∘ p) j = _
  rw [symmetric_row]
  congr 1
  exact Equiv.prod_comp p fun k => U t (y.1 k, y.2 k) (u k)

def compressedCycle (t : Flag) (π : Fin 5 → Fin 5) : Matrix H5 H5 ℂ :=
  W5ᴴ * branch (U t) π * W5

private theorem branch_entry {I H B E : Type} [Fintype I] [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (V : Matrix (B × E) I ℂ)
    (W : Matrix (Fin 5 → I) H ℂ) (π : Fin 5 → Fin 5) (i j : H) :
    (Wᴴ * branch V π * W) i j =
      ∑ y : (Fin 5 → B) × (Fin 5 → E),
        star ((act V * W) (y.1 ∘ π, y.2) i) * (act V * W) y j := by
  have h : Wᴴ * branch V π * W = (act V * W)ᴴ * Tensor.slot π * (act V * W) := by
    simp only [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Tensor.slot, of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]

theorem cycle_entry (t : Flag) (π : Fin 5 → Fin 5) (i j : H5) :
    compressedCycle t π i j =
      ∑ y : Dbl, star (onSym t (y.1 ∘ π, y.2) i) * onSym t y j := by
  exact branch_entry (U t) W5 π i j

theorem compressed_conjugate (t : Flag) (π π' : Fin 5 → Fin 5) (p : Equiv.Perm (Fin 5))
    (h : p ∘ π = π' ∘ p) : compressedCycle t π = compressedCycle t π' := by
  apply Matrix.ext
  intro i j
  rw [cycle_entry, cycle_entry]
  conv_lhs => rw [← Equiv.sum_comp (simul p)]
  apply Finset.sum_congr rfl
  intro y _
  have he : ((simul p y).1 ∘ π, (simul p y).2) = simul p (y.1 ∘ π', y.2) := by
    change ((y.1 ∘ p) ∘ π, y.2 ∘ p) = ((y.1 ∘ π') ∘ p, y.2 ∘ p)
    rw [Function.comp_assoc, h]
    rfl
  rw [he, simultaneous, simultaneous]

theorem class_average {K : Type} [Fintype K] [Nonempty K]
    (t : Flag) (π : Fin 5 → Fin 5) (C : K → Fin 5 → Fin 5)
    (hc : ∀ k, ∃ p : Equiv.Perm (Fin 5), p ∘ C k = π ∘ p) :
    ((Fintype.card K : ℂ)⁻¹) • (∑ k : K, compressedCycle t (C k)) = compressedCycle t π := by
  have h (k : K) : compressedCycle t (C k) = compressedCycle t π := by
    obtain ⟨p, hp⟩ := hc k
    exact compressed_conjugate t _ _ p hp
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := K))), one_smul]

private theorem slot_inverse (π π' : Fin 5 → Fin 5)
    (h : ∀ i, π (π' i) = i) (h' : ∀ i, π' (π i) = i) :
    (Tensor.slot (B := F) (E := F) π)ᴴ = Tensor.slot π' := by
  apply Matrix.ext
  intro i j
  have he : (i.1 ∘ π, i.2) = j ↔ (j.1 ∘ π', j.2) = i := by
    constructor
    · intro hij
      subst j
      simp [Function.comp_assoc, show π ∘ π' = id from funext h]
    · intro hij
      subst i
      simp [Function.comp_assoc, show π' ∘ π = id from funext h']
  simp only [Matrix.conjTranspose_apply, Tensor.slot, of_apply, he]
  split <;> simp

theorem compressed_hermitian (t : Flag) (π π' : Fin 5 → Fin 5)
    (h : ∀ i, π (π' i) = i) (h' : ∀ i, π' (π i) = i)
    (p : Equiv.Perm (Fin 5)) (hp : ∀ i, p (π' i) = π (p i)) :
    (compressedCycle t π)ᴴ = compressedCycle t π := by
  refine Eq.trans ?_ (compressed_conjugate t π' π p (funext hp))
  simp only [compressedCycle, branch, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, slot_inverse π π' h h', Matrix.mul_assoc]

theorem pair_hermitian (t : Flag) :
    (compressedCycle t ![1,0,2,3,4])ᴴ = compressedCycle t ![1,0,2,3,4] :=
  compressed_hermitian t _ ![1,0,2,3,4] (by decide) (by decide) (Equiv.refl _) (by decide)

theorem triple_hermitian (t : Flag) :
    (compressedCycle t ![1,2,0,3,4])ᴴ = compressedCycle t ![1,2,0,3,4] :=
  compressed_hermitian t _ ![2,0,1,3,4] (by decide) (by decide) (Equiv.swap 1 2) (by decide)

theorem quadruple_hermitian (t : Flag) :
    (compressedCycle t ![1,2,3,0,4])ᴴ = compressedCycle t ![1,2,3,0,4] :=
  compressed_hermitian t _ ![3,0,1,2,4] (by decide) (by decide) (Equiv.swap 1 3) (by decide)

theorem quintuple_hermitian (t : Flag) :
    (compressedCycle t ![1,2,3,4,0])ᴴ = compressedCycle t ![1,2,3,4,0] :=
  compressed_hermitian t _ ![4,0,1,2,3] (by decide) (by decide)
    ((Equiv.swap 1 4).trans (Equiv.swap 2 3)) (by decide)

/-- A direct compression, before taking the Hermitian part. -/
def direct (t : Flag) : Matrix H5 H5 ℂ :=
  (10000 : ℂ)⁻¹ •
    ((103384 : ℂ) • compressedCycle t ![1,0,2,3,4] -
    (182890 : ℂ) • compressedCycle t ![1,2,0,3,4] +
    (175592 : ℂ) • compressedCycle t ![1,2,3,0,4] -
    (65336 : ℂ) • compressedCycle t ![1,2,3,4,0])

theorem direct_hermitian (t : Flag) : (direct t)ᴴ = direct t := by
  simp [direct, Matrix.conjTranspose_smul, pair_hermitian, triple_hermitian,
    quadruple_hermitian, quintuple_hermitian]

theorem direct_average :
    W5ᴴ * flagAverage * W5 = ((Fintype.card Flag : ℝ)⁻¹) • ∑ t : Flag, direct t := by
  simp only [flagAverage, polynomial, direct, compressedCycle, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_sum, Matrix.sum_mul]

/-- The compression itself is Hermitian. The Hermitian part in the general
definition of the lift therefore introduces no change in the SDP matrix. -/
theorem moment_direct :
    momentOperator W5 = ((Fintype.card Flag : ℝ)⁻¹) • ∑ t : Flag, direct t := by
  have h : W5ᴴ * flagAverageᴴ * W5 = W5ᴴ * flagAverage * W5 := by
    have h1 : (W5ᴴ * flagAverage * W5)ᴴ = W5ᴴ * flagAverage * W5 := by
      simp only [direct_average, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_sum, direct_hermitian]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using h1
  rw [momentOperator, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h,
    ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, direct_average]

/-- The distinct retained-slot permutations conjugate to a given cycle. -/
abbrev CycleClass (π : Fin 5 → Fin 5) :=
  {σ : Fin 5 → Fin 5 // ∃ p : Equiv.Perm (Fin 5), p ∘ σ = π ∘ p}

instance (π : Fin 5 → Fin 5) : Nonempty (CycleClass π) :=
  ⟨⟨π, Equiv.refl _, rfl⟩⟩

open scoped Classical in
def classTerm (t : Flag) (π : Fin 5 → Fin 5) : Matrix H5 H5 ℂ :=
  ((Fintype.card (CycleClass π) : ℂ)⁻¹) •
    ∑ σ : CycleClass π, compressedCycle t σ.val

theorem classTerm_eq (t : Flag) (π : Fin 5 → Fin 5) :
    classTerm t π = compressedCycle t π := by
  classical
  exact class_average t π (fun σ : CycleClass π => σ.val) (fun σ => σ.property)

/-- Equation (class) with compression distributed over each finite sum. -/
theorem moment_class :
    momentOperator W5 = ((Fintype.card Flag : ℝ)⁻¹) •
    ∑ t : Flag, (10000 : ℂ)⁻¹ •
      ((103384 : ℂ) • classTerm t ![1,0,2,3,4] -
      (182890 : ℂ) • classTerm t ![1,2,0,3,4] +
      (175592 : ℂ) • classTerm t ![1,2,3,0,4] -
      (65336 : ℂ) • classTerm t ![1,2,3,4,0]) := by
  simp only [moment_direct, direct, classTerm_eq]

end FiveQubit.Final

#print axioms FiveQubit.Final.class_average

#print axioms FiveQubit.Final.moment_class
