import FiveQubit.Symmetric

/-!
# Four positions in characteristic five

Every unordered four-tuple has a unique mean and a unique centered
multiset. Common translation changes only the mean. This gives the index
equivalence used for the four-copy factor of the cut in Appendix B.
-/
noncomputable section
namespace FiveQubit.Mean
open FiveQubit.Gates

abbrev Four := Sym Site 4

def total {n : ℕ} (a : Sym Site n) : Site := (a : Multiset Site).sum

def shift {n : ℕ} (c : Site) (a : Sym Site n) : Sym Site n :=
  a.map (fun x => x+c)

theorem shift_zero {n : ℕ} (a : Sym Site n) : shift 0 a = a := by
  simp [shift]

theorem shift_shift {n : ℕ} (c d : Site) (a : Sym Site n) :
    shift c (shift d a) = shift (d+c) a := by
  simp only [shift, Sym.map_map, Function.comp_def, add_assoc]

private theorem sum_shift (c : Site) (a : Multiset Site) :
    (a.map (fun x => x+c)).sum = a.sum + a.card • c := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons,
      ih, add_smul, one_smul]
    ac_rfl

theorem total_shift {n : ℕ} (c : Site) (a : Sym Site n) :
    total (shift c a) = total a + n • c := by
  rw [total, shift, Sym.coe_map, sum_shift, Sym.card_coe, total]

theorem four_neg : ∀ c : Site, (4 : ℕ) • c = -c := by decide +kernel
theorem five_zero : ∀ c : Site, (5 : ℕ) • c = 0 := by decide +kernel

theorem total_shift_five (c : Site) (a : Sym Site 5) : total (shift c a) = total a := by
  rw [total_shift, five_zero, add_zero]

/-- The inverse of 4 modulo 5 is −1. -/
def center (a : Four) : Site := -total a

theorem center_spec (a : Four) : (4 : ℕ) • center a = total a := by
  rw [four_neg, center, neg_neg]

theorem center_shift (c : Site) (a : Four) :
    center (shift c a) = center a + c := by
  unfold center
  rw [total_shift, four_neg, neg_add, neg_neg]

/-- After the first position r is selected from a five-copy ket of total
position a, the remaining four positions have mean r − a. -/
theorem center_after_cut (r : Site) (s : Four) :
    center s = r - total (Sym.cons r s) := by
  simp [center, total, Sym.coe_cons]

abbrev Relative := {a : Four // total a = 0}

def relative (a : Four) : Relative :=
  ⟨shift (-center a) a, by
    rw [total_shift, four_neg, neg_neg, center, add_neg_cancel]⟩

theorem relative_shift (c : Site) (a : Four) :
    relative (shift c a) = relative a := by
  apply Subtype.ext
  change shift (-center (shift c a)) (shift c a) = shift (-center a) a
  rw [center_shift, shift_shift]
  congr 1
  simp [add_comm]

/-- Index-level equivalence for the two factors of the four-copy space. -/
def coord : Four ≃ Site × Relative where
  toFun a := (center a,relative a)
  invFun x := shift x.1 x.2.val
  left_inv a := by
    change shift (center a) (shift (-center a) a) = a
    rw [shift_shift, neg_add_cancel, shift_zero]
  right_inv x := by
    rcases x with ⟨c,s⟩
    change (center (shift c s.val), relative (shift c s.val)) = (c,s)
    rw [center_shift, relative_shift, center, s.property, neg_zero, zero_add]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change shift (-center s.val) s.val = s.val
      rw [center, s.property, neg_zero, neg_zero, shift_zero]

theorem coord_shift (c : Site) (a : Four) :
    coord (shift c a) = ((coord a).1+c,(coord a).2) :=
  Prod.ext (center_shift c a) (relative_shift c a)

theorem relative_dim : Fintype.card Relative = 819 := by
  have h := Fintype.card_congr coord
  rw [Tensor.sym4_dim, Fintype.card_prod] at h
  have hs : Fintype.card Site = 25 := by
    rw [Fintype.card_prod, ZMod.card]
  rw [hs] at h
  omega

def fourEquiv : Four ≃ Site × Fin 819 :=
  coord.trans (Equiv.prodCongr (Equiv.refl Site) (Fintype.equivFinOfCardEq relative_dim))

/-- Character associated to a common momentum displacement. -/
def phase (p x : Site) : ℂ :=
  ZMod.stdAddChar (p.1*x.1 + p.2*x.2)

private theorem total_phase (p : Site) (s : Multiset Site) :
    (s.map (phase p)).prod = phase p s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [phase]
  | @cons x t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih]
    simp only [phase, Prod.fst_add, Prod.snd_add, ← AddChar.map_add_eq_mul]
    congr 1
    ring

/-- A common modulation on four copies has the conjugate phase on
the mean alone. This identifies the conjugate representation in Eq. (34). -/
theorem phase_four (p : Site) (a : Four) :
    ((a : Multiset Site).map (phase p)).prod = star (phase p (coord a).1) := by
  rw [total_phase]
  change phase p (total a) = star (phase p (-total a))
  simp only [phase, Prod.fst_neg, Prod.snd_neg, star_phase]
  congr 1
  ring

#print axioms phase_four
#print axioms coord
#print axioms relative_dim
#print axioms center_after_cut
end FiveQubit.Mean
