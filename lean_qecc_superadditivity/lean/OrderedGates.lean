import ListsSelection
import ConstructionFejer

/-! An explicit ordered digit decoder. The beta fractions precede all
signs, each cosine sign precedes the corresponding sine sign, and the
phase digits come last in every descending dimension. -/
namespace QECC.Construction
open Finset Real
noncomputable section

structure Plan (X : Type) where
  lists : List GateList
  read : Digits lists → X

def mapPlan {X Y : Type} (p : Plan X) (f : X → Y) : Plan Y := ⟨p.lists, f ∘ p.read⟩
def purePlan {X : Type} (x : X) : Plan X := ⟨[],fun _ => x⟩

def splitDigits (ls rs : List GateList) : Digits (ls++rs) → Digits ls × Digits rs :=
  match ls with
  | [] => fun z => ((),z)
  | g::tail => fun z =>
    let p := splitDigits tail rs z.2
    ((z.1,p.1),p.2)

def pairPlan {X Y : Type} (p : Plan X) (q : Plan Y) : Plan (X×Y) :=
  ⟨p.lists++q.lists, fun d => let s := splitDigits p.lists q.lists d; (p.read s.1,q.read s.2)⟩

theorem split_mean (ls rs : List GateList) (f : Digits ls → Digits rs → ℝ) :
    listMean (ls++rs) (fun d => let s := splitDigits ls rs d; f s.1 s.2) =
      listMean ls (fun x => listMean rs (f x)) := by
  induction ls with
  | nil => rfl
  | cons g t ih =>
    change (∑ i, g.weight i * listMean (t++rs) (fun d =>
      let s := splitDigits t rs d; f (i,s.1) s.2)) = _
    change _ = ∑ i, g.weight i * listMean t (fun x => listMean rs (f (i,x)))
    exact sum_congr rfl fun i _ => congrArg (g.weight i * ·) (ih (fun x y => f (i,x) y))

def tabPlan {X : Type} : (n : ℕ) → (Fin n → Plan X) → Plan (Fin n → X)
  | 0,_ => purePlan Fin.elim0
  | n+1,f => mapPlan (pairPlan (f 0) (tabPlan n (Fin.tail f))) (fun p => Fin.cons p.1 p.2)

def uniformList (t : ℕ) : GateList where
  last := t
  weight _ := ((t:ℝ)+1)⁻¹
  positive _ := by positivity
  total := by simp [show (t:ℝ)+1 ≠ 0 by positivity]

def betaList (N j : ℕ) (h : j < 2*N+1) : GateList where
  last := 2*N
  weight v := let z := (1+Real.cos (nodeAngle (2*N+1) v))/2
              ((j:ℝ)+1)*(1-z)^j * weight N (2*N+1) v
  positive v := beta_weight_pos rfl v.isLt j
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun v : ℕ =>
      let z := (1+Real.cos (nodeAngle (2*N+1) v))/2
      ((j:ℝ)+1)*(1-z)^j * weight N (2*N+1) v)]
    exact beta_weights_sum rfl _ h

def digitPlan (g : GateList) : Plan (Fin (g.last+1)) := ⟨[g],fun d => d.1⟩

def betaPlan (N j : ℕ) (h : j<2*N+1) : Plan ℝ := mapPlan (digitPlan (betaList N j h))
  (fun v => (1+Real.cos (nodeAngle (2*N+1) v))/2)

def phasePlan (N : ℕ) : Plan ℝ := mapPlan (digitPlan (uniformList (2*N)))
  (fun v => 2*Real.pi*v/(2*N+1))

def signPlan : Plan Bool := mapPlan (digitPlan (uniformList 1)) (fun v => decide (v.val=0))

abbrev GateLayer (n : ℕ) := ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → ℝ) × (Fin (n+1) → ℝ))

def layerPlan (N n : ℕ) (h : n ≤ 2*N+1) : Plan (GateLayer n) := by
  let z := tabPlan n (fun j => betaPlan N (n-1-j.val) (by have := j.isLt; omega))
  let bits := tabPlan n (fun _ => pairPlan signPlan signPlan)
  let phases := tabPlan (n+1) (fun _ => phasePlan N)
  exact mapPlan (pairPlan z (pairPlan bits phases)) fun p =>
    ((fun j => (p.2.1 j).1,fun j => (p.2.1 j).2),p.1,p.2.2)

def GateParameters : ℕ → Type
  | 0 => GateLayer 0
  | n+1 => GateLayer (n+1) × GateParameters n

def circuitPlan (N : ℕ) : (n : ℕ) → n ≤ 2*N+1 → Plan (GateParameters n)
  | 0,h => layerPlan N 0 h
  | n+1,h => pairPlan (layerPlan N (n+1) h) (circuitPlan N n (by omega))

def arrayPlan (N n A I : ℕ) (h : n ≤ 2*N+1) : Plan (Fin A → Fin I → GateParameters n) :=
  tabPlan A (fun _ => tabPlan I (fun _ => circuitPlan N n h))

def chosen {X : Type} (p : Plan X) (f : X → ℝ) : X := p.read (selectedDigits p.lists (f ∘ p.read))

theorem chosen_le_average {X : Type} (p : Plan X) (f : X → ℝ) :
    f (chosen p f) ≤ ∑ d, leafWeight p.lists d * f (p.read d) := by
  exact (selectedDigits_le_mean p.lists (f ∘ p.read)).trans_eq (listMean_eq_sum ..)

#print axioms chosen_le_average
end
end QECC.Construction
