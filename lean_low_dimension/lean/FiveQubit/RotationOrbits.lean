import FiveQubit.Geometry

/-!
# The 25 representative displacement sectors

The label of a sector is a pair (a,b) of total positions and modulation
frequencies. The two physical axes use momentum scales 1 and 2.
This file checks the finite orbit classification only. To transport
an operator inequality one must additionally establish covariance.
-/
namespace FiveQubit.RotationOrbits

open FiveQubit.Geometry

abbrev Sector := K × K
abbrev AxisRep := Fin 5
abbrev Rep := AxisRep × AxisRep
abbrev Rotation := Flag × Flag

/-- The Boolean is false on the first physical axis and true on the second.
The residue 3 is the inverse of 2 in the prime field. -/
def coord (s : Bool) (x : K) : K := (x.1, if s then 3*x.2 else x.2)
def decode (s : Bool) (x : K) : K := (x.1, if s then 2*x.2 else x.2)
def normAxis (s : Bool) (x : K) : F := nm (coord s x)
def rot (s : Bool) (i : Flag) (x : K) : K := decode s (mul (flag i) (coord s x))

def rep (k : AxisRep) : K :=
  match k with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (0,1)
  | 4 => (0,2)

def power (i : Flag) : ℕ := ([0,2,4,1,5,3] : List ℕ).get i

set_option maxHeartbeats 6000000

theorem coord_inverse : ∀ s x, decode s (coord s x) = x ∧ coord s (decode s x) = x := by
  decide +kernel

/-- The generator is 3+2θ. In the unscaled labels its matrices agree with
the two formulas of Section S3 of the Supplemental Material. -/
theorem generator : ∀ (s : Bool) (q p : F),
    rot s 3 (q,p) = (3*q + (if s then 2 else 4)*p, (if s then 4 else 2)*q + 3*p) := by
  decide +kernel

theorem powers : ∀ s i x, rot s i x = (rot s 3)^[power i] x := by
  decide +kernel

theorem period : ∀ s x, (rot s 3)^[6] x = x := by decide +kernel

theorem norm_zero : ∀ s x, normAxis s x = 0 ↔ x = (0,0) := by decide +kernel

theorem orbit_norm : ∀ s x y, (∃ i, rot s i x = y) ↔ normAxis s x = normAxis s y := by
  decide +kernel

theorem norm_rep_exists : ∀ s r, ∃ k, normAxis s (rep k) = r := by decide +kernel
theorem norm_rep_inj : ∀ s k l, normAxis s (rep k) = normAxis s (rep l) → k=l := by
  decide +kernel

theorem free : ∀ s k, k ≠ (0:AxisRep) → ∀ i j, rot s i (rep k) = rot s j (rep k) → i=j := by
  decide +kernel

/-- Regroup total positions and frequencies by physical axis. This permutation
is its own inverse. -/
def axes (x : Sector) : K × K := ((x.1.1,x.2.1),(x.1.2,x.2.2))

def norms (x : Sector) : F × F := (normAxis false (axes x).1, normAxis true (axes x).2)

def act (g : Rotation) (x : Sector) : Sector :=
  axes (rot false g.1 (axes x).1, rot true g.2 (axes x).2)

def representative (r : Rep) : Sector := axes (rep r.1,rep r.2)

theorem act_norm (x y : Sector) : (∃ g, act g x = y) ↔ norms x = norms y := by
  have h (g : Rotation) : act g x = y ↔
      rot false g.1 (axes x).1 = (axes y).1 ∧ rot true g.2 (axes x).2 = (axes y).2 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h₁,h₂⟩
      unfold act
      rw [h₁,h₂]
      rfl
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨h₁,h₂⟩ := (h g).mp hg
    exact Prod.ext ((orbit_norm _ _ _).mp ⟨g.1,h₁⟩) ((orbit_norm _ _ _).mp ⟨g.2,h₂⟩)
  · intro he
    obtain ⟨i,hi⟩ := (orbit_norm false (axes x).1 (axes y).1).mpr (congrArg Prod.fst he)
    obtain ⟨j,hj⟩ := (orbit_norm true (axes x).2 (axes y).2).mpr (congrArg Prod.snd he)
    exact ⟨(i,j),(h (i,j)).mpr ⟨hi,hj⟩⟩

/-- Exactly one of the 25 listed representatives can reach any given sector. -/
theorem classify (x : Sector) : ∃! r, ∃ g, act g (representative r) = x := by
  obtain ⟨k,hk⟩ := norm_rep_exists false (norms x).1
  obtain ⟨l,hl⟩ := norm_rep_exists true (norms x).2
  have h : norms (representative (k,l)) = norms x := Prod.ext hk hl
  refine ⟨(k,l), (act_norm _ _).mpr h, ?_⟩
  intro r hr
  have he := ((act_norm _ _).mp hr).trans h.symm
  exact Prod.ext (norm_rep_inj false r.1 k (congrArg Prod.fst he))
    (norm_rep_inj true r.2 l (congrArg Prod.snd he))

theorem sector_count : Fintype.card Sector = 625 := by
  simp [Sector,K,F,Fintype.card_prod,ZMod.card]

theorem representative_count : Fintype.card Rep = 25 := by
  simp [Rep,AxisRep,Fintype.card_prod]

abbrev AxisOrbit (s : Bool) (k : AxisRep) := {x : K // normAxis s (rep k) = normAxis s x}

def points (s : Bool) (k : AxisRep) (i : Flag) : AxisOrbit s k :=
  ⟨rot s i (rep k), (orbit_norm _ _ _).mp ⟨i,rfl⟩⟩

theorem axis_count (s : Bool) (k : AxisRep) :
    Fintype.card (AxisOrbit s k) = if k = 0 then 1 else 6 := by
  by_cases h : k=0
  · subst k
    rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨rep 0,rfl⟩, ?_⟩
    intro x
    apply Subtype.ext
    have hz : normAxis s (rep 0) = 0 := (norm_zero s _).mpr rfl
    exact (norm_zero s x.1).mp (x.2.symm.trans hz)
  · rw [ite_eq_right h]
    have hbij : Function.Bijective (points s k) := by
      constructor
      · intro i j he
        exact free s k h i j (congrArg Subtype.val he)
      · intro x
        obtain ⟨i,hi⟩ := (orbit_norm s (rep k) x.1).mpr x.2
        exact ⟨i,Subtype.ext hi⟩
    exact (Fintype.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Fintype.card_fin 6)

abbrev Orbit (r : Rep) := {x : Sector // norms (representative r) = norms x}

def splitOrbit (r : Rep) : Orbit r ≃ AxisOrbit false r.1 × AxisOrbit true r.2 where
  toFun x := (⟨(axes x.val).1, congrArg Prod.fst x.property⟩,
    ⟨(axes x.val).2, congrArg Prod.snd x.property⟩)
  invFun y := ⟨axes (y.1.val,y.2.val), Prod.ext y.1.property y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The weights agree with the multiplicities in setup5.py. -/
theorem orbit_size (r : Rep) :
    Fintype.card (Orbit r) =
      (if r.1 = 0 then 1 else 6) * (if r.2 = 0 then 1 else 6) := by
  rw [Fintype.card_congr (splitOrbit r), Fintype.card_prod, axis_count, axis_count]

/-- A predicate on sectors can be checked on these 25 labels provided it
is preserved by the two rotations. No operator symmetry is assumed implicitly. -/
theorem transport {P : Sector → Prop}
    (rotate : ∀ x g, P x → P (act g x)) (test : ∀ r, P (representative r)) :
    ∀ x, P x := by
  intro x
  obtain ⟨r,⟨g,hg⟩,_⟩ := classify x
  rw [← hg]
  exact rotate _ g (test r)


theorem rot_id : ∀ s x, rot s 0 x = x := by decide +kernel

/-- It suffices to check preservation for the two generator actions. -/
theorem generator_transport {P : Sector → Prop}
    (firstGen : ∀ x, P x → P (act (3,0) x))
    (secondGen : ∀ x, P x → P (act (0,3) x))
    (test : ∀ r, P (representative r)) : ∀ x, P x := by
  apply transport _ test
  intro x g hx
  have left (n : ℕ) : P (axes (((rot false 3)^[n]) (axes x).1,(axes x).2)) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have step := firstGen _ ih
      change P (axes (rot false 3 (((rot false 3)^[n]) (axes x).1),
        rot true 0 (axes x).2)) at step
      rw [rot_id] at step
      rw [Function.iterate_succ_apply']
      exact step
  have right (m n : ℕ) :
      P (axes (((rot false 3)^[m]) (axes x).1, ((rot true 3)^[n]) (axes x).2)) := by
    induction n with
    | zero => exact left m
    | succ n ih =>
      have step := secondGen _ ih
      change P (axes (rot false 0 (((rot false 3)^[m]) (axes x).1),
        rot true 3 (((rot true 3)^[n]) (axes x).2))) at step
      rw [rot_id] at step
      rw [Function.iterate_succ_apply']
      exact step
  unfold act
  rw [powers, powers true]
  exact right _ _

#print axioms generator_transport
#print axioms classify
#print axioms orbit_size
#print axioms transport
end FiveQubit.RotationOrbits

