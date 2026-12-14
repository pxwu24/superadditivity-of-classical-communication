import Construction

/-! The ordered rule as a function returning all selected digits. Its
initial mean is the explicit weighted sum over the full Cartesian product.
A circuit decoder may assign an arbitrary concrete matrix array to a leaf. -/
namespace QECC.Construction
open Finset
noncomputable section
structure GateList where
  last : ℕ
  weight : Fin (last+1) → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

def Digits : List GateList → Type
  | [] => Unit
  | g :: tail => Fin (g.last+1) × Digits tail

instance digitsFinite : ∀ lists : List GateList, Fintype (Digits lists)
  | [] => inferInstanceAs (Fintype Unit)
  | g :: tail =>
    letI := digitsFinite tail
    inferInstanceAs (Fintype (Fin (g.last+1) × Digits tail))

def leafWeight : (ls : List GateList) → Digits ls → ℝ
  | [], _ => 1
  | g::tail, u => g.weight u.1 * leafWeight tail u.2

def listMean : (ls : List GateList) → (Digits ls → ℝ) → ℝ
  | [], f => f ()
  | g::tail, f => ∑ i, g.weight i * listMean tail (fun rest => f (i,rest))

theorem listMean_eq_sum (ls : List GateList) (f : Digits ls → ℝ) :
    listMean ls f = ∑ u, leafWeight ls u * f u := by
  induction ls with
  | nil =>
    change f () = ∑ u : Unit, 1*f u
    rw [Fintype.sum_unique, one_mul]
  | cons g ls ih =>
    change (∑ i, g.weight i * listMean ls (fun rest => f (i,rest))) =
      ∑ u : Fin (g.last+1) × Digits ls, (g.weight u.1 * leafWeight ls u.2) * f u
    simp_rw [ih, Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]

def firstUnder (g : GateList) (v : Fin (g.last+1) → ℝ) : Fin (g.last+1) :=
  let good := univ.filter (fun i => v i ≤ ∑ j, g.weight j * v j)
  good.min' (by
    obtain ⟨j,h⟩ := exists_choice_le_mean g.weight v g.positive g.total
    exact ⟨j, mem_filter.mpr ⟨mem_univ j,h⟩⟩)

theorem firstUnder_ok (g : GateList) (v : Fin (g.last+1) → ℝ) :
    v (firstUnder g v) ≤ ∑ j, g.weight j * v j := by
  unfold firstUnder
  let good := univ.filter (fun i : Fin (g.last+1) => v i ≤ ∑ j, g.weight j * v j)
  have non : good.Nonempty := by
    obtain ⟨i,hi⟩ := exists_choice_le_mean g.weight v g.positive g.total
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  exact (Finset.mem_filter.mp (good.min'_mem non)).2

theorem firstUnder_first (g : GateList) (v : Fin (g.last+1) → ℝ) (i : Fin (g.last+1))
    (hi : v i ≤ ∑ j, g.weight j * v j) : firstUnder g v ≤ i := by
  unfold firstUnder
  exact Finset.min'_le (univ.filter (fun k : Fin (g.last+1) => v k ≤ ∑ j, g.weight j * v j))
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)

def selectedDigits : (ls : List GateList) → (Digits ls → ℝ) → Digits ls
  | [], _ => ()
  | g::tail, f =>
    let i := firstUnder g (fun j => listMean tail (fun rest => f (j,rest)))
    (i,selectedDigits tail (fun rest => f (i,rest)))

theorem selectedDigits_le_mean (ls : List GateList) (f : Digits ls → ℝ) :
    f (selectedDigits ls f) ≤ listMean ls f := by
  induction ls with
  | nil => exact le_rfl
  | cons g tail ih =>
    let v := fun i : Fin (g.last+1) => listMean tail (fun rest => f (i,rest))
    exact (ih (fun rest => f (firstUnder g v,rest))).trans (firstUnder_ok g v)

theorem selected_array_certificate {A : Type*} (ls : List GateList) (decode : Digits ls → A)
    (H : A → ℝ) (mean : (∑ u, leafWeight ls u * H (decode u)) < 1) :
    H (decode (selectedDigits ls (H ∘ decode))) < 1 := by
  exact (selectedDigits_le_mean ls (H ∘ decode)).trans_lt ((listMean_eq_sum ..).symm ▸ mean)

#print axioms selected_array_certificate
end
end QECC.Construction
