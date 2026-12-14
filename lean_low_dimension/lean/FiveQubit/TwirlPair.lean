import FiveQubit.Twirl
import FiveQubit.Physical

/-!
# Two uses of the orbit identity

Apply independent displacements on the first qudit of each input.  The
proof operates on arbitrary joint density matrices via a tensor-product
entry identity.  The input may be entangled across the two uses.
-/
noncomputable section
namespace FiveQubit.Twirl
open Matrix Finset ZMod AddChar FiveQubit.Gates
open scoped Kronecker ComplexOrder

private theorem tensor_entry {ι : Type} [Fintype ι]
    (X Y : Matrix ι ι ℂ) (A : Matrix (ι × ι) (ι × ι) ℂ) (a b c d : ι) :
    ((X ⊗ₖ Y) * A * (X ⊗ₖ Y)ᴴ) (a,b) (c,d) =
      (X * (Matrix.of fun r s =>
        (Y * A.submatrix (fun j => (r,j)) (fun k => (s,k)) * Yᴴ) b d) * Xᴴ) a c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.of_apply, Matrix.submatrix_apply, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun l _ => ?_
  ring

def Q (x : Gates.Joint) := P x.1 ⊗ₖ P x.2

private def shiftBack (x : Gates.Joint) (y : Site) := (y.1-x.1.1,y.2-x.2.1)

theorem Q_unitary (x : Gates.Joint) : (Q x)ᴴ * Q x = 1 := by
  rw [Q, conjTranspose_kronecker, ← mul_kronecker_mul, P_unitary, P_unitary,
    one_kronecker_one]

theorem Q_entry (x : Gates.Joint) (A : Matrix Site Site ℂ) (b c : Site) :
    (Q x * A * (Q x)ᴴ) b c =
      stdAddChar ((b.1-c.1)*x.1.2) * (stdAddChar ((b.2-c.2)*x.2.2) *
        A (shiftBack x b) (shiftBack x c)) := by
  rcases b with ⟨b,e⟩
  rcases c with ⟨c,f⟩
  rw [Q, tensor_entry, P_entry, Matrix.of_apply, P_entry]
  rfl

private theorem P_row (b c : F) (A : F → F → ℂ) :
    (∑ u : Site, stdAddChar ((b-c)*u.2) * A (b-u.1) (c-u.1)) =
      if b = c then 5 * ∑ k, A k k else 0 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, character_sum, Nat.cast_ofNat]
  by_cases h : b = c
  · subst c
    simp only [sub_self, ite_true, ← Finset.mul_sum]
    exact congrArg ((5 : ℂ) * ·) (Equiv.sum_comp (Equiv.subLeft b) (fun k : F => A k k))
  · simp [h,sub_ne_zero.mpr h]

theorem Q_sum (ρ : State Site) :
    ∑ u : Gates.Joint, Q u * ρ.mat * (Q u)ᴴ = (25 : ℂ) • (1 : Matrix Site Site ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hv (u : Site) :
      ∑ v : Site, (Q (u,v) * ρ.mat * (Q (u,v))ᴴ) (a,b) (c,d) =
      stdAddChar ((a-c)*u.2) *
        (if b = d then 5 * ∑ k, ρ.mat (a-u.1,k) (c-u.1,k) else 0) := by
    simp only [Q_entry, shiftBack, ← Finset.mul_sum]
    exact congrArg (stdAddChar ((a-c)*u.2) * ·)
      (P_row b d fun j k => ρ.mat (a-u.1,j) (c-u.1,k))
  simp only [hv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  rw [P_row a c (fun r s => if b = d then 5 * ∑ k, ρ.mat (r,k) (s,k) else 0)]
  have ht := ρ.tr_one
  rw [Matrix.trace,Fintype.sum_prod_type] at ht
  by_cases h : a = c <;> by_cases h' : b = d <;>
    norm_num [h, h', ← Finset.mul_sum, show (∑ i, ∑ k, ρ.mat (i,k) (i,k)) = 1 from ht]

def R₂ (x : Gates.Joint) := R x.1 ⊗ₖ R x.2
def T₂ (x : Gates.Joint) := T x.1 (other x.1) ⊗ₖ T x.2 (other x.2)

theorem R₂_unitary (x : Gates.Joint) : (R₂ x)ᴴ * R₂ x = 1 := by
  rw [R₂, conjTranspose_kronecker, ← mul_kronecker_mul, R_unitary, R_unitary,
    one_kronecker_one]

theorem shift₂ (x : Gates.Joint) (t : Gates.Flag × Gates.Flag) :
    U₂ t * R₂ x = T₂ x * U₂ t := by
  rw [U₂, R₂, T₂, ← mul_kronecker_mul, shift, shift, mul_kronecker_mul]

private theorem tensor_shift (x : Gates.Joint) (A : Matrix Gates.Joint Gates.Joint ℂ)
    (b c e : Site) :
    (T₂ x * A * (T₂ x)ᴴ) (reorder (b,e)) (reorder (c,e)) =
    stdAddChar ((b.1-c.1)*x.1.2) * (stdAddChar ((b.2-c.2)*x.2.2) *
      A (reorder (shiftBack x b,(e.1-(other x.1).1,e.2-(other x.2).1)))
        (reorder (shiftBack x c,(e.1-(other x.1).1,e.2-(other x.2).1)))) := by
  change (T₂ x * A * (T₂ x)ᴴ) ((b.1,e.1),(b.2,e.2)) ((c.1,e.1),(c.2,e.2)) = _
  rw [T₂, tensor_entry, T_conjugate, Matrix.of_apply, T_conjugate]
  rfl

private theorem tensor_reduced (x : Gates.Joint) (A : Matrix Gates.Joint Gates.Joint ℂ)
    (b c : Site) :
    (∑ e, (T₂ x * A * (T₂ x)ᴴ) (reorder (b,e)) (reorder (c,e))) =
    stdAddChar ((b.1-c.1)*x.1.2) * (stdAddChar ((b.2-c.2)*x.2.2) *
      ∑ e, A (reorder (shiftBack x b,e)) (reorder (shiftBack x c,e))) := by
  simp only [tensor_shift, ← Finset.mul_sum]
  congr 1
  congr 1
  exact Equiv.sum_comp
    (Equiv.prodCongr (Equiv.subRight (other x.1).1) (Equiv.subRight (other x.2).1))
    (fun e => A (reorder (shiftBack x b,e)) (reorder (shiftBack x c,e)))

def displaced₂ (ρ : State Gates.Joint) (x : Gates.Joint) :=
  State.encode (R₂ x) (R₂_unitary x) ρ

theorem pair_cov (ρ : State Gates.Joint) (x : Gates.Joint) (t : Gates.Flag × Gates.Flag) :
    (pair (displaced₂ ρ x) t).mat = Q x * (pair ρ t).mat * (Q x)ᴴ := by
  have h : U₂ t * (R₂ x * ρ.mat * (R₂ x)ᴴ) * (U₂ t)ᴴ =
      T₂ x * (U₂ t * ρ.mat * (U₂ t)ᴴ) * (T₂ x)ᴴ := by
    have hh := congrArg Matrix.conjTranspose (shift₂ x t)
    rw [conjTranspose_mul,conjTranspose_mul] at hh
    rw [← Matrix.mul_assoc (U₂ t), ← Matrix.mul_assoc (U₂ t), shift₂]
    simp only [Matrix.mul_assoc, hh]
  ext b c
  rw [Q_entry]
  simp only [pair, displaced₂, State.encode, branch, Matrix.sum_apply, Matrix.submatrix_apply, h]
  exact tensor_reduced x (U₂ t * ρ.mat * (U₂ t)ᴴ) b c

def msg₂ (ρ : State Ten) (x : Gates.Joint) : State Ten :=
  encode₂ (displaced₂ (reset₂ ρ) x)

theorem msg₂_branch (ρ : State Ten) (x : Gates.Joint) (t : Gates.Flag × Gates.Flag) :
    (pair (reset₂ (msg₂ ρ x)) t).mat = Q x * (pair (reset₂ ρ) t).mat * (Q x)ᴴ := by
  rw [msg₂, reset₂_encode₂, pair_cov]

theorem phi₂_entropy (ρ : State Ten) (x : Gates.Joint) :
    (phi₂ (msg₂ ρ x)).entropy = (phi₂ ρ).entropy := by
  have h (t : Gates.Flag × Gates.Flag) :
      (pair (reset₂ (msg₂ ρ x)) t).entropy = (pair (reset₂ ρ) t).entropy :=
    entropy_cov _ _ _ (Q_unitary x) (msg₂_branch ρ x t)
  simp only [phi₂, paired, State.entropy_flagged, h]

theorem average_msg₂ (ρ : State Ten) :
    average phi₂ (Ensemble.uniform (msg₂ ρ)) = State.mixed ((Gates.Flag × Gates.Flag) × Site) := by
  let E := Ensemble.uniform (msg₂ ρ)
  change State.blend E.p E.nonneg E.normalized
    (fun x => State.flagged (pair (reset₂ (msg₂ ρ x)))) = _
  rw [State.blend_flagged E.p E.nonneg E.normalized (fun x => pair (reset₂ (msg₂ ρ x)))]
  apply State.ext
  ext ⟨t,b⟩ ⟨s,c⟩
  rw [State.flagged_apply]
  change (if t = s then (Fintype.card (Gates.Flag × Gates.Flag) : ℝ)⁻¹ •
      ((∑ x : Gates.Joint, (Fintype.card Gates.Joint : ℝ)⁻¹ • (pair (reset₂ (msg₂ ρ x)) t).mat) b c)
    else 0) =
    ((Fintype.card ((Gates.Flag × Gates.Flag) × Site) : ℝ)⁻¹ •
      (1 : Matrix ((Gates.Flag × Gates.Flag) × Site) ((Gates.Flag × Gates.Flag) × Site) ℂ)) (t,b) (s,c)
  simp only [msg₂_branch, ← Finset.smul_sum, Q_sum, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, smul_eq_mul, Fintype.card_prod, ZMod.card, Prod.mk.injEq]
  by_cases h : t=s <;> by_cases h' : b=c <;>
    norm_num [h,h',Gates.Joint,Site,Fintype.card_prod,ZMod.card]

/-- The orbit under 25 independent choices on each use works even when
the initial state is entangled across the uses. -/
theorem orbit₂ (ρ : State Ten) :
    ∃ E : Ensemble (State Ten), average phi₂ E = State.mixed ((Gates.Flag × Gates.Flag) × Site) ∧
    ∀ j, (phi₂ (E.msg j)).entropy = (phi₂ ρ).entropy :=
  ⟨Ensemble.uniform (msg₂ ρ), average_msg₂ ρ, phi₂_entropy ρ⟩

#print axioms orbit₂
end FiveQubit.Twirl
