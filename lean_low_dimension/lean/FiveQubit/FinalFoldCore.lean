import FiveQubit.Physical
import FiveQubit.Result

/-!
# The two-Kraus fold in the revised Letter
The seven high basis vectors go coherently to levels 0 through 6.
The channel uses the existing flag coordinate convention.
-/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates
open scoped Kronecker ComplexOrder

def branch (j : Five) : Bool := decide (j.val ≥ 25)

def destination (j : Five) : Site :=
  let i := j.val % 25
  ((i / 5 : ℕ), (i % 5 : ℕ))

theorem label_injective : ∀ i j : Five,
    branch i = branch j → destination i = destination j → i = j := by
  decide +kernel

theorem low_slot : ∀ x : Site, branch (slot x) = false ∧ destination (slot x) = x := by
  decide +kernel

theorem slot_destination : ∀ j : Five,
    (slot (destination j)).val = if 25 ≤ j.val then j.val - 25 else j.val := by
  decide +kernel

def foldK (b : Bool) : Matrix Site Five ℂ :=
  Matrix.of fun x j => if branch j = b then (if destination j = x then 1 else 0) else 0

theorem accepts : foldK false = embedᴴ := by
  ext x j
  have h : j = slot x ↔ branch j = false ∧ destination j = x := by
    constructor
    · rintro rfl; exact low_slot x
    · rintro ⟨a,b⟩
      exact label_injective _ _ (a.trans (low_slot x).1.symm) (b.trans (low_slot x).2.symm)
  simp only [foldK, Matrix.of_apply, Matrix.conjTranspose_apply, embed, apply_ite star,
    star_one, star_zero,h,← ite_and]

/-- Operator R on the original 32-dimensional register. -/
def R := embed * foldK true

theorem R_entry (i j : Five) :
    R i j = if 25 ≤ j.val ∧ i.val = j.val - 25 then 1 else 0 := by
  simp only [R, Matrix.mul_apply, embed, foldK, Matrix.of_apply,
    mul_ite,mul_one,mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : 25 ≤ j.val
  · simp [branch,h,Fin.ext_iff,slot_destination]
  · simp [branch,h]

theorem restrict_R : embedᴴ * R = foldK true := by
  rw [R,← Matrix.mul_assoc,embed_isometry,Matrix.one_mul]

theorem QR : embed * embedᴴ * R = R := by
  rw [Matrix.mul_assoc,restrict_R,R]

theorem foldK_complete : ∑ b, (foldK b)ᴴ * foldK b = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    foldK, Matrix.of_apply,apply_ite star,star_one,star_zero,ite_mul,zero_mul,
    one_mul, Finset.sum_ite_irrel,Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Matrix.one_apply]
  by_cases h : i = j
  · subst i; simp
  · have hh : ¬ (branch j = branch i ∧ destination j = destination i) :=
      fun e => h (label_injective _ _ e.1 e.2).symm
    simp [h,← ite_and,hh]

theorem R_adjoint : Rᴴ * R = 1 - embed * embedᴴ := by
  have h := foldK_complete
  rw [Fintype.sum_bool,accepts,Matrix.conjTranspose_conjTranspose] at h
  rw [R, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc embedᴴ,
      embed_isometry,Matrix.one_mul]
  exact eq_sub_of_add_eq h

theorem foldK_embed (b : Bool) : foldK b * embed = if b=false then 1 else 0 := by
  cases b with
  | false => simpa only [accepts,ite_true] using embed_isometry
  | true =>
    ext i j
    simp [foldK, Matrix.mul_apply, embed, mul_ite, Finset.sum_ite_eq', (low_slot j).1]

def applyK {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I]
    (T : I → Matrix Y X ℂ) (hc : ∑ i, (T i)ᴴ * T i = 1) (ρ : State X) : State Y where
  mat := ∑ i, T i * ρ.mat * (T i)ᴴ
  psd := posSemidef_sum _ fun i _ => ρ.psd.mul_mul_conjTranspose_same (T i)
  tr_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (T _) ρ.mat]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hc, Matrix.one_mul, ρ.tr_one]

def fold := applyK foldK foldK_complete

theorem inverse_of_kraus {X Y I : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {T : I → Matrix Y X ℂ} (hc : ∑ i, (T i)ᴴ * T i = 1)
    {B : Matrix X Y ℂ} (hb : Bᴴ * B = 1) (j : I)
    (ht : ∀ i, T i * B = if i=j then 1 else 0) (ρ : State Y) :
    applyK T hc (ρ.encode B hb) = ρ := by
  apply State.ext
  have h (i : I) :
      T i * (B * ρ.mat * Bᴴ) * (T i)ᴴ =
        if i=j then ρ.mat else 0 := by
    rw [Matrix.mul_assoc (T i), Matrix.mul_assoc (B * ρ.mat),
      ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,ht]
    split <;> simp
  change ∑ i, T i * (B * ρ.mat * Bᴴ) * (T i)ᴴ = _
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem fold_encode (ρ : State Site) : fold (ρ.encode embed embed_isometry) = ρ :=
  inverse_of_kraus foldK_complete embed_isometry false foldK_embed ρ

theorem fold_onto : Function.Surjective fold :=
  fun ρ => ⟨ρ.encode embed embed_isometry, fold_encode ρ⟩

def foldK₂ (ij : Bool × Bool) : Matrix Joint Ten ℂ :=
  foldK ij.1 ⊗ₖ foldK ij.2

theorem foldK₂_complete : ∑ ij, (foldK₂ ij)ᴴ * foldK₂ ij = 1 := by
  have h : (∑ i, (foldK i)ᴴ * foldK i) ⊗ₖ (∑ j, (foldK j)ᴴ * foldK j) =
      (1 : Matrix Ten Ten ℂ) := by rw [foldK_complete, one_kronecker_one]
  rw [← h, Fintype.sum_prod_type]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, foldK₂, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

def fold₂ := applyK foldK₂ foldK₂_complete

theorem foldK₂_embed₂ (ij : Bool × Bool) :
    foldK₂ ij * embed₂ = if ij = (false,false) then 1 else 0 := by
  rcases ij with ⟨i,j⟩
  rw [foldK₂, embed₂, ← mul_kronecker_mul, foldK_embed, foldK_embed]
  cases i <;> cases j <;> simp

theorem fold₂_encode₂ (ρ : State Joint) : fold₂ (encode₂ ρ) = ρ :=
  inverse_of_kraus foldK₂_complete embed₂_isometry (false,false) foldK₂_embed₂ ρ

theorem fold₂_onto : Function.Surjective fold₂ :=
  fun ρ => ⟨encode₂ ρ,fold₂_encode₂ ρ⟩

def phi (ρ : State Five) := State.flagged (single (fold ρ))
def phi₂ (ρ : State Ten) := paired (fold₂ ρ)

end FiveQubit.Fold
