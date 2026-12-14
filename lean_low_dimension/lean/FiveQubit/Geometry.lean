import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# The finite phase space of the two-use code
Coordinates and conventions are those of Eqs. (15)–(21) of the Letter.
All equalities of phases below are equalities of exponents modulo five.
-/

namespace FiveQubit.Geometry

abbrev F := ZMod 5
abbrev K := F × F
abbrev Flag := Fin 6
abbrev Direction := Fin 6

/-- Multiplication on coordinates in `F[θ]/(θ²−2)`. -/
def mul (t u : K) : K := (t.1 * u.1 + 2 * t.2 * u.2, t.1 * u.2 + t.2 * u.1)

def bar (u : K) : K := (u.1, -u.2)
def nm (u : K) : F := u.1 * u.1 - 2 * u.2 * u.2
def scale (a : F) (u : K) : K := (a * u.1, a * u.2)

def flag (i : Flag) : K :=
  match i with
  | 0 => (1,0)
  | 1 => (2,2)
  | 2 => (2,3)
  | 3 => (3,2)
  | 4 => (3,3)
  | 5 => (4,0)

def gen (i : Direction) : K :=
  match i with
  | 0 => (0,1)
  | 1 => (1,0)
  | 2 => (1,1)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (1,4)

def dir (i j : Flag) : Direction :=
  match i with
  | 0 => ([0,3,4,2,5,1] : List Direction).get j
  | 1 => ([4,0,3,5,1,2] : List Direction).get j
  | 2 => ([3,4,0,1,2,5] : List Direction).get j
  | 3 => ([5,2,1,0,4,3] : List Direction).get j
  | 4 => ([2,1,5,3,0,4] : List Direction).get j
  | 5 => ([1,5,2,4,3,0] : List Direction).get j

set_option maxHeartbeats 4000000

theorem flags : ∀ x : K, nm x = 1 ↔ ∃ i : Flag, flag i = x := by decide +kernel
theorem flag_inj : ∀ i j, flag i = flag j → i = j := by decide +kernel

theorem dir_unique : ∀ i j k, dir i j = dir i k → j = k := by decide +kernel

def key (i j : Flag) : K := gen (dir i j)

def first (z : K) : K := mul (0, 2) (bar z)
def second (u : K) : K := mul (0, 3) u

def line (i j : Flag) (u : K) : Prop :=
  second u = mul (flag j) (first (mul (flag i) u))

instance (i j : Flag) (u : K) : Decidable (line i j u) :=
  inferInstanceAs (Decidable (second u = mul (flag j) (first (mul (flag i) u))))

def read (u w : K) : F := u.2 * w.1 - u.1 * w.2

theorem dir_bijective (i : Flag) : Function.Bijective (dir i) :=
  Function.Injective.bijective_of_finite (fun j k => dir_unique i j k)

noncomputable def flagDir (i : Flag) : Flag ≃ Direction := Equiv.ofBijective _ (dir_bijective i)

/-- The six inputs giving each direction are parametrized by the first flag. -/
noncomputable def dirFiber (d : Direction) : Flag ≃ {p : Flag × Flag // dir p.1 p.2 = d} where
  toFun i := ⟨(i, (flagDir i).symm d), (flagDir i).apply_symm_apply d⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    change (i, (flagDir i).symm d) = (i,j)
    rw [← h]
    exact congrArg (Prod.mk i) ((flagDir i).symm_apply_apply j)

theorem dir_six (d : Direction) :
    Fintype.card {p : Flag × Flag // dir p.1 p.2 = d} = 6 :=
  (Fintype.card_congr (dirFiber d)).symm.trans (Fintype.card_fin 6)

/-- For arbitrary prescribed value b, the free coordinate parametrizes
the five messages with that readout. -/
def free (d : Direction) (w : K) : F := if d = 0 then w.2 else w.1
def param (d : Direction) (b a : F) : K :=
  if d = 0 then (b,a) else (a, (gen d).2 * a - b)

theorem read_param : ∀ d b a, read (gen d) (param d b a) = b := by decide +kernel
theorem free_param : ∀ d b a, free d (param d b a) = a := by decide +kernel
theorem param_inv : ∀ d w, param d (read (gen d) w) (free d w) = w := by decide +kernel
theorem param_zero : ∀ d a, param d 0 a = scale a (gen d) := by decide +kernel

def readFiber (d : Direction) (b : F) : F ≃ {w : K // read (gen d) w = b} where
  toFun a := ⟨param d b a, read_param d b a⟩
  invFun w := free d w.val
  left_inv := free_param d b
  right_inv := by
    rintro ⟨w, hw⟩
    apply Subtype.ext
    change param d b (free d w) = w
    rw [← hw, param_inv]

theorem read_five (d : Direction) (b : F) :
    Fintype.card {w : K // read (gen d) w = b} = 5 :=
  (Fintype.card_congr (readFiber d b)).symm.trans (ZMod.card 5)

theorem line_iff_zero : ∀ i j u, line i j u ↔ read (key i j) u = 0 := by decide +kernel

theorem line_iff_scale (i j : Flag) (u : K) :
    line i j u ↔ ∃ a : F, u = scale a (key i j) := by
  rw [line_iff_zero]
  unfold key
  constructor
  · intro hu
    refine ⟨free (dir i j) u, ?_⟩
    rw [← param_zero, ← hu]
    exact (param_inv _ _).symm
  · rintro ⟨a, rfl⟩
    rw [← param_zero]
    exact read_param _ _ _

theorem exactly_five (i j : Flag) :
    Fintype.card {u : K // line i j u} = 5 := by
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun u => line_iff_zero i j u)).trans
    (read_five (dir i j) 0)

/-- Cross-multiplied Eq. (19), allowing u = 0. -/
theorem line_cross : ∀ i j u, line i j u ↔
    mul (flag i) u = mul (flag j) (-u.1, u.2) := by decide +kernel

theorem key_nonzero : ∀ i j, key i j ≠ (0,0) := by decide +kernel

theorem second_key_nonzero : ∀ i j, first (mul (flag i) (key i j)) ≠ (0,0) := by
  decide +kernel

/-- The Weyl exponent of W(q,p) at |x⟩. The residue three is 1/2. -/
def weyl (q p x : F) : F := p * (x + 3*q)

/-- The graph specifies the translation and modulation on the second use. -/
theorem graph_components : ∀ u z : K,
    first z = (z.2,2*z.1) ∧ second u = (u.2,3*u.1) := by decide +kernel

/-- Eq. (15), with message w = (m,n). -/
def phase (w : K) (r h j k : F) : F :=
  r*k + 2*h*j + w.2*r - w.1*k

/-- Sum of the four Weyl exponents on a graph element.
The second physical coordinate carries twice its label's momentum. -/
def graphWeyl (u z : K) (r h j k : F) : F :=
  weyl u.1 u.2 r + weyl z.1 (2*z.2) h +
  weyl (first z).1 (first z).2 j + weyl (second u).1 (2*(second u).2) k

theorem twice_inj : ∀ a b : F, 2*a = 2*b → a = b := by decide +kernel

theorem twice_weyl : ∀ q p x, 2*weyl q p x = p * (2*x + q) := by decide +kernel

/-- The graph action on every computational coefficient of every message
has the same phase. This proves the sign in Eq. (21) directly. -/
theorem graph_eigenphase (u z w : K) (r h j k : F) :
    phase w r h j k + graphWeyl u z r h j k =
    phase w (r+u.1) (h+z.1) (j+(first z).1) (k+(second u).1) + read u w := by
  apply twice_inj
  obtain ⟨h₁, h₂⟩ := graph_components u z
  unfold graphWeyl
  rw [h₁,h₂]
  change 2 * (phase w r h j k + (weyl u.1 u.2 r + weyl z.1 (2*z.2) h +
    weyl z.2 (2*z.1) j + weyl u.2 (2*(3*u.1)) k)) =
    2 * (phase w (r+u.1) (h+z.1) (j+z.2) (k+u.2) + read u w)
  rw [← mul_assoc (2:F) 3 u.1, show (2:F)*3=1 by decide, one_mul]
  rw [mul_add (2:F) (phase _ _ _ _ _) _, mul_add (2:F) (_ + _) (weyl _ _ _),
      mul_add (2:F) (_ + _) (weyl _ _ _), mul_add (2:F) (weyl _ _ _) (weyl _ _ _)]
  simp only [twice_weyl, phase, read]
  ring

theorem scaled_read (a : F) (u w : K) : read (scale a u) w = a * read u w := by
  simp only [scale, read]
  ring

theorem commute_phase (q p m n x : F) :
    weyl m n x + weyl q p (x+m) =
    weyl q p x + weyl m n (x+q) + read (q,p) (m,n) := by
  simp only [weyl,read]
  ring

/-- Two messages have equal readout at direction d iff their difference
belongs to the corresponding direction. -/
theorem collide (i j : Flag) (w w' : K) :
    read (key i j) w = read (key i j) w' ↔ line i j (w - w') := by
  rw [line_iff_zero, ← sub_eq_zero]
  have h : read (key i j) w - read (key i j) w' = read (key i j) (w-w') := by
    simp only [read, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [h]

/-- The ordinary maximally entangled graph keeps a whole plane for
a conjugate flag pair, and no nonzero Weyl otherwise. -/
theorem ordinary_bell : ∀ i j u,
    bar (mul (flag i) u) = mul (flag j) (bar u) ↔
    flag j = bar (flag i) ∨ u = (0,0) := by decide +kernel

theorem conj_flag : ∀ i, ∃ j, flag j = bar (flag i) := by decide +kernel

theorem conjugate_unique (i : Flag) : ∃! j, flag j = bar (flag i) := by
  obtain ⟨j,hj⟩ := conj_flag i
  exact ⟨j,hj, fun k hk => flag_inj k j (hk.trans hj.symm)⟩

theorem all_directions : ∀ w : K, ∃ d, read (gen d) w = 0 := by decide +kernel
theorem one_direction : ∀ w : K, w ≠ (0,0) → ∀ d e,
    read (gen d) w = 0 → read (gen e) w = 0 → d = e := by decide +kernel

/-- Distinct messages collide for one direction only. -/
theorem collision_unique (w w' : K) (hne : w ≠ w') :
    ∃! d, read (gen d) w = read (gen d) w' := by
  have heq (d : Direction) : read (gen d) w = read (gen d) w' ↔
      read (gen d) (w - w') = 0 := by
    rw [← sub_eq_zero]
    have h : read (gen d) w - read (gen d) w' = read (gen d) (w-w') := by
      simp only [read, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [h]
  obtain ⟨d, hd⟩ := all_directions (w - w')
  exact ⟨d, (heq d).mpr hd, fun e he =>
    one_direction (w - w') (sub_ne_zero.mpr hne) e d ((heq e).mp he) hd⟩

/-! ## Gate covariance on displacement labels -/

/-- Support of the kernel in Eq. (5). -/
def support (t : K) (j h : F) : Prop := t.2 ≠ 0 ∨ j = t.1*h
instance (t : K) (j h : F) : Decidable (support t j h) :=
  inferInstanceAs (Decidable (t.2 ≠ 0 ∨ j = t.1*h))

def den (t : K) : F := if t.2 = 0 then 1 else 2*t.2
def num (t : K) (j h : F) : F :=
  if t.2 = 0 then 0 else 2*j*h - t.1*(j*j+h*h)

theorem den_ne : ∀ i, den (flag i) ≠ 0 := by decide +kernel

/-- Qₜ W(v,ℓ) and W(v',ℓ') Qₜ have the same support. -/
theorem gate_support : ∀ i (z : K) (j h : F),
    support (flag i) j (h+z.1) ↔
    support (flag i) (j - (mul (bar (flag i)) z).1) h := by decide +kernel

/-- With the shared nonzero denominator cleared the exponents agree.
This covers both the quadratic Fourier gates and the two permutation gates. -/
theorem gate_phase : ∀ i (z : K) (j h : F),
    support (flag i) j (h+z.1) →
    num (flag i) j (h+z.1) + den (flag i)*weyl z.1 (2*z.2) h =
    let c := mul (bar (flag i)) z
    num (flag i) (j-c.1) h + den (flag i)*weyl c.1 (2*c.2) (j-c.1) := by
  decide +kernel

def perm (r j : F) : K := (2*r-j, j-r)
def undo (y d : F) : K := (y+d, y+2*d)
theorem left_perm : ∀ r j, undo (perm r j).1 (perm r j).2 = (r,j) := by decide +kernel
theorem right_perm : ∀ y d, perm (undo y d).1 (undo y d).2 = (y,d) := by decide +kernel

/-- The respective displacements on B and E after the permutation. -/
def outB (u c : K) : K := (2*u.1 - c.1, u.2 + 2*c.2)
def outE (u c : K) : K := (c.1 - u.1, u.2 + 4*c.2)

theorem perm_shift (r j : F) (u c : K) :
    perm (r + u.1) (j + c.1) =
    ((perm r j).1 + (outB u c).1, (perm r j).2 + (outE u c).1) := by
  apply Prod.ext <;> simp only [perm, outB, outE] <;> ring

theorem perm_weyl (r j : F) (u c : K) :
    weyl u.1 u.2 r + weyl c.1 (2*c.2) j =
    weyl (outB u c).1 (outB u c).2 (perm r j).1 +
    weyl (outE u c).1 (outE u c).2 (perm r j).2 := by
  simp only [weyl,perm,outB,outE]
  ring

def branchB (i : Flag) (u z : K) := outB u (mul (bar (flag i)) z)
def branchE (i : Flag) (u z : K) := outE u (mul (bar (flag i)) z)

/-- Only the retained plane has zero environment label. -/
theorem retained_plane : ∀ i u z, branchE i u z = (0,0) ↔ z = mul (flag i) u := by
  decide +kernel

theorem retained_label : ∀ i u, branchB i u (mul (flag i) u) = (u.1,3*u.2) := by
  decide +kernel

theorem discarded_plane : ∀ i u z, branchB i u z = (0,0) ↔ z = scale 2 (mul (flag i) u) := by
  decide +kernel

theorem discarded_label : ∀ i u, branchE i u (scale 2 (mul (flag i) u)) = (u.1,-u.2) := by
  decide +kernel

#print axioms exactly_five
#print axioms graph_eigenphase
#print axioms gate_phase
#print axioms retained_plane
end FiveQubit.Geometry

