import FiveQubit.Witness

/-!
# A 25-message orbit for one use

The same 25 displacements on the first physical qudit randomize every
retained qudit.  Their action on the lost qudit disappears under tracing.
Consequently the average output is maximally mixed even though the
ensemble need not average to a maximally mixed input.
-/
noncomputable section
namespace FiveQubit.Twirl
open Matrix Finset ZMod AddChar FiveQubit.Gates
open FiveQubit.Geometry (weyl)
open scoped Kronecker ComplexOrder

/-- The Weyl matrix indexed by a pair (shift, momentum). -/
def P (u : Site) : Matrix F F ℂ := Matrix.of fun y x =>
  if y - u.1 = x then stdAddChar (weyl u.1 u.2 x) else 0

theorem P_entry (u : Site) (A : Matrix F F ℂ) (b c : F) :
    (P u * A * (P u)ᴴ) b c =
      stdAddChar ((b-c)*u.2) * A (b-u.1) (c-u.1) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_phase]
  have h : (b - c) * u.2 =
      weyl u.1 u.2 (b-u.1) + -weyl u.1 u.2 (c-u.1) := by unfold weyl; ring
  rw [h, map_add_eq_mul]
  ring

theorem P_unitary (u : Site) : (P u)ᴴ * P u = 1 := by
  apply mul_eq_one_comm.mp
  ext b c
  have h := P_entry u 1 b c
  rw [Matrix.mul_one] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  by_cases h' : b = c <;> simp [h']

theorem P_sum (ρ : State F) :
    ∑ u : Site, P u * ρ.mat * (P u)ᴴ = (5 : ℂ) • (1 : Matrix F F ℂ) := by
  ext b c
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, P_entry, ← Finset.sum_mul,
    character_sum, Nat.cast_ofNat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : b = c
  · subst c
    have he := Equiv.sum_comp (Equiv.subLeft b) (fun k : F => ρ.mat k k)
    change (∑ q : F, ρ.mat (b - q) (b - q)) = Matrix.trace ρ.mat at he
    simp only [sub_self, ite_true, ← Finset.mul_sum, he, ρ.tr_one]
  · simp [h,sub_ne_zero.mpr h]

/-- Choose the first input label so its retained shift is exactly q. -/
def label (u : Site) : Site := (3 * u.1,u.2)
def other (u : Site) : Site := (-(3 * u.1),u.2)
def R (u : Site) := Readout.V (label u) (0,0)

theorem R_tensor (u : Site) :
    R u = P (label u) ⊗ₖ (1 : Matrix F F ℂ) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  simp only [R, Readout.V, Matrix.of_apply, kronecker_apply, Matrix.one_apply, P,
    Prod.mk.injEq, add_zero, mul_zero, zero_mul, weyl, sub_eq_iff_eq_add]
  split_ifs <;> simp_all

theorem R_unitary (u : Site) : (R u)ᴴ * R u = 1 := by
  rw [R_tensor, conjTranspose_kronecker, ← mul_kronecker_mul, P_unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, one_kronecker_one]

private theorem labels : ∀ (i : Geometry.Flag) (u : Site),
    Geometry.branchB i (label u) (0,0) = u ∧
    Geometry.branchE i (label u) (0,0) = other u := by decide +kernel

theorem shift (u : Site) (t : Gates.Flag) :
    U t * R u = T u (other u) * U t := by
  let i : Geometry.Flag := t
  have h := U_cov i (label u) (0,0)
  rw [(labels i u).1,(labels i u).2] at h
  exact h

private def back (u v y : Site) : Site := (y.1-u.1,y.2-v.1)
private def phase (u v x : Site) :=
  stdAddChar (weyl u.1 u.2 x.1 + weyl v.1 v.2 x.2)

private theorem T_entry (u v y x : Site) :
    T u v y x = if back u v y = x then phase u v x else 0 := by
  simp [T, back, phase, Prod.ext_iff, sub_eq_iff_eq_add]

theorem T_conjugate (u v : Site) (A : Matrix Site Site ℂ) (b c e : F) :
    (T u v * A * (T u v)ᴴ) (b,e) (c,e) =
      stdAddChar ((b-c)*u.2) * A (b-u.1,e-v.1) (c-u.1,e-v.1) := by
  rw [Matrix.mul_apply, sum_eq_single (back u v (c,e))]
  rotate_left
  ·
    intro r _ hr
    rw [Matrix.conjTranspose_apply, T_entry, ite_eq_right (Ne.symm hr), star_zero, mul_zero]
  · simp
  rw [Matrix.mul_apply, sum_eq_single (back u v (b,e))]
  rotate_left
  ·
    intro r _ hr
    rw [T_entry, ite_eq_right (Ne.symm hr), zero_mul]
  · simp
  rw [T_entry, ite_eq_left rfl, Matrix.conjTranspose_apply, T_entry, ite_eq_left rfl]
  simp only [phase, back, star_phase]
  have h : (b-c)*u.2 =
      (weyl u.1 u.2 (b-u.1) + weyl v.1 v.2 (e-v.1)) +
      -(weyl u.1 u.2 (c-u.1) + weyl v.1 v.2 (e-v.1)) := by unfold weyl; ring
  conv_rhs => rw [h, map_add_eq_mul]
  ring

theorem T_reduced (u v : Site) (A : Matrix Site Site ℂ) (b c : F) :
    ∑ e, (T u v * A * (T u v)ᴴ) (b,e) (c,e) =
      stdAddChar ((b-c)*u.2) * ∑ e, A (b-u.1,e) (c-u.1,e) := by
  simp only [T_conjugate, ← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight v.1) (fun e : F => A (b-u.1,e) (c-u.1,e))

def displaced (ρ : State Site) (u : Site) := State.encode (R u) (R_unitary u) ρ

theorem single_cov (ρ : State Site) (u : Site) (t : Gates.Flag) :
    (single (displaced ρ u) t).mat = P u * (single ρ t).mat * (P u)ᴴ := by
  have h : U t * (R u * ρ.mat * (R u)ᴴ) * (U t)ᴴ =
      T u (other u) * (U t * ρ.mat * (U t)ᴴ) * (T u (other u))ᴴ := by
    have hh := congrArg Matrix.conjTranspose (shift u t)
    rw [conjTranspose_mul,conjTranspose_mul] at hh
    rw [← Matrix.mul_assoc (U t), ← Matrix.mul_assoc (U t), shift]
    simp only [Matrix.mul_assoc, hh]
  ext b c
  rw [P_entry]
  simp only [single, displaced, State.keep, State.encode, Matrix.sum_apply, Matrix.submatrix_apply, h]
  exact T_reduced u (other u) (U t * ρ.mat * (U t)ᴴ) b c

theorem entropy_cov {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ ρ : State ι) (A : Matrix ι ι ℂ) (hu : Aᴴ * A = 1)
    (h : σ.mat = A * ρ.mat * Aᴴ) : σ.entropy = ρ.entropy := by
  have he : σ.mat.charpoly.roots = ρ.mat.charpoly.roots := by
    rw [h, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [σ.psd.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.psd.isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hm := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) he
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hm
  exact congrArg Multiset.sum hm

def msg (ρ : State (Fin 32)) (u : Site) : State (Fin 32) :=
  State.encode embed embed_isometry (displaced (restrict32 ρ) u)

theorem msg_branch (ρ : State (Fin 32)) (u : Site) (t : Gates.Flag) :
    (one (msg ρ u) t).mat = P u * (one ρ t).mat * (P u)ᴴ := by
  have h : restrict32 (msg ρ u) = displaced (restrict32 ρ) u :=
    State.ext (reset_encode (displaced (restrict32 ρ) u).mat)
  unfold one
  rw [h, single_cov]

theorem phi_entropy (ρ : State (Fin 32)) (u : Site) :
    (phi (msg ρ u)).entropy = (phi ρ).entropy := by
  have h (t : Gates.Flag) : (one (msg ρ u) t).entropy = (one ρ t).entropy :=
    entropy_cov _ _ _ (P_unitary u) (msg_branch ρ u t)
  simp only [phi, State.entropy_flagged, h]

theorem average_msg (ρ : State (Fin 32)) :
    average phi (Ensemble.uniform (msg ρ)) = State.mixed Output := by
  let E := Ensemble.uniform (msg ρ)
  change State.blend E.p E.nonneg E.normalized
    (fun u => State.flagged (one (msg ρ u))) = _
  rw [State.blend_flagged E.p E.nonneg E.normalized (fun u => one (msg ρ u))]
  apply State.ext
  ext ⟨t,b⟩ ⟨s,c⟩
  rw [State.flagged_apply]
  change (if t = s then (Fintype.card Gates.Flag : ℝ)⁻¹ •
      ((∑ u : Site, (Fintype.card Site : ℝ)⁻¹ • (one (msg ρ u) t).mat) b c)
    else 0) =
    ((Fintype.card Output : ℝ)⁻¹ • (1 : Matrix Output Output ℂ)) (t,b) (s,c)
  simp only [msg_branch, ← Finset.smul_sum, P_sum, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, smul_eq_mul, Fintype.card_prod, ZMod.card, Prod.mk.injEq]
  by_cases h : t=s <;> by_cases h' : b=c <;> norm_num [h,h',Output,Site,Fintype.card_prod,ZMod.card]

/-- A uniform ensemble of 25 messages attains a maximally mixed output
while preserving the output entropy of every initial state. -/
theorem orbit (ρ : State (Fin 32)) :
    ∃ E : Ensemble (State (Fin 32)), average phi E = State.mixed Output ∧
    ∀ j, (phi (E.msg j)).entropy = (phi ρ).entropy :=
  ⟨Ensemble.uniform (msg ρ), average_msg ρ, phi_entropy ρ⟩

#print axioms orbit
end FiveQubit.Twirl
