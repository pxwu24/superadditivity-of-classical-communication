import FiveQubit.Gates
import FiveQubit.Scalar
import FiveQubit.Dual
import FiveQubit.Concavity
import FiveQubit.Pure

/-!
# A sufficient certificate for the physical one-use channel

The input of the channel is a complex density matrix of size 32. The only
remaining input to the final one-use inequality in this module is a dual
certificate with the moment identity, normalization and splitting conditions.
The definitions do not name a minimizer or use a search over input states.
-/

open Matrix Finset Real
open scoped ComplexOrder
noncomputable section
namespace FiveQubit

def mean {T : Type} [Fintype T] (f : T → ℝ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ i, f i

theorem mean_mono {T : Type} [Fintype T] {f g : T → ℝ} (h : ∀ i, f i ≤ g i) :
    mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)

@[simp] theorem mean_const {T : Type} [Fintype T] [Nonempty T] (c : ℝ) :
    mean (fun _ : T => c) = c := by
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) c

theorem mean_add {T : Type} [Fintype T] (f g : T → ℝ) :
    mean (fun t => f t + g t) = mean f + mean g := by
  simp only [mean, sum_add_distrib, mul_add]

def avgS {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (a : T → State I) :=
  mean (fun t => (a t).entropy)

open Gates
/-- The one-copy branches on the active subspace and the reset on five qubits. -/
def single (ρ : State Site) (t : Flag) : State F :=
  (ρ.encode (U t) (U_isometry t)).keep

def restrict32 (ρ : State (Fin 32)) : State Site :=
  ⟨reset ρ.mat, reset_psd _ ρ.psd, (reset_trace _).trans ρ.tr_one⟩

def one (ρ : State (Fin 32)) : Flag → State F := single (restrict32 ρ)

theorem restrict32_onto : Function.Surjective restrict32 := by
  intro ρ
  exact ⟨ρ.encode embed embed_isometry, State.ext (reset_encode ρ.mat)⟩

def vectorState (x : Site → ℂ) (hx : (Dual.projector x).trace = 1) : State Site :=
  ⟨Dual.projector x, Dual.projector_psd x, hx⟩

theorem single_blend {J : Type} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h1 : ∑ j, p j = 1) (s : J → State Site) (t : Flag) :
    single (State.blend p hp h1 s) t =
      State.blend p hp h1 (fun j => single (s j) t) := by
  apply State.ext
  ext a b
  simp only [single, State.keep, State.encode, State.blend, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [sum_comm]
  simp only [Finset.smul_sum]

/-- Entropy concavity extends a *uniform* pure-input estimate to mixed inputs. -/
theorem pure_suffices {c : ℝ}
    (hpure : ∀ (x : Site → ℂ) (hx : (Dual.projector x).trace = 1),
      c ≤ avgS (single (vectorState x hx))) (ρ : State Site) :
    c ≤ avgS (single ρ) := by
  obtain ⟨v,hv,he⟩ := ρ.decomposition
  let s := fun i => vectorState (v i) (hv i)
  have hr : ρ = State.blend ρ.eig ρ.eig_nonneg ρ.eig_sum s := State.ext he
  have point (t : Flag) :
      ∑ i, ρ.eig i * (single (s i) t).entropy ≤ (single ρ t).entropy := by
    have h := State.entropy_blend ρ.eig ρ.eig_nonneg ρ.eig_sum (fun i => single (s i) t)
    rw [← single_blend, ← hr] at h
    exact h
  calc
    c = ∑ i, ρ.eig i * c := by rw [← sum_mul, ρ.eig_sum, one_mul]
    _ ≤ ∑ i, ρ.eig i * avgS (single (s i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpure _ (hv i)) (ρ.eig_nonneg i)
    _ = mean (fun t => ∑ i, ρ.eig i * (single (s i) t).entropy) := by
      unfold avgS mean
      rw [sum_comm (s := univ) (t := univ) (f := fun t i => ρ.eig i * (single (s i) t).entropy)]
      simp only [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mean_mono point

/-- This is a mathematical specification for the missing large-scale witness.
The unproved data can be seen by expanding this proposition. The witness
may use any basis of the symmetric space and of the four-copy factor. -/
def Fits {H B : Type} [Fintype H] [Fintype B]
    (S : Matrix (Site × B) H ℂ) (M : Matrix H H ℂ) : Prop :=
  ∀ (x : Site → ℂ) (hx : (Dual.projector x).trace = 1),
    ∃ (v : H → ℂ) (b : B → ℂ),
      (Dual.projector v).trace = 1 ∧ S *ᵥ v = Dual.tensor x b ∧
      mean (fun t => Simplex.moment (single (vectorState x hx) t).eig) =
         (M * Dual.projector v).trace.re

def Certificate : Prop :=
  ∃ (S : Matrix (Site × Fin 20475) (Fin 118755) ℂ)
    (M : Matrix (Fin 118755) (Fin 118755) ℂ)
    (Q : Matrix (Site × Fin 20475) (Site × Fin 20475) ℂ),
    Fits S M ∧ Q.PosSemidef ∧
    ((2.04322 : ℝ) • (1 : Matrix (Fin 118755) (Fin 118755) ℂ) -
       (M + Dual.adj S Q)).PosSemidef

theorem global_from_dual {H B : Type} [Fintype H] [DecidableEq H] [Fintype B]
    {S : Matrix (Site × B) H ℂ} {M : Matrix H H ℂ}
    {Q : Matrix (Site × B) (Site × B) ℂ}
    (hfit : Fits S M) (hQ : Q.PosSemidef)
    (hdual : ((2.04322 : ℝ) • (1 : Matrix H H ℂ) - (M + Dual.adj S Q)).PosSemidef)
    (ρ : State Site) : 0.80527 ≤ avgS (single ρ) := by
  apply pure_suffices _ ρ
  intro x hx
  obtain ⟨v,b,hv,ht,hval⟩ := hfit x hx
  have hm := Dual.product_bound hQ hdual hv ht
  rw [← hval] at hm
  let a := single (vectorState x hx)
  have h := mean_mono (fun t => Simplex.entropy_moment (by exact ZMod.card 5) (a t))
  rw [mean_const,mean_add] at h
  unfold avgS
  dsimp only [a] at h
  linarith only [h,hm]

theorem one_bound (cert : Certificate) (ρ : State (Fin 32)) :
    0.80527 ≤ avgS (one ρ) := by
  obtain ⟨S,M,Q,hfit,hQ,hdual⟩ := cert
  exact global_from_dual hfit hQ hdual (restrict32 ρ)

end FiveQubit
#print axioms FiveQubit.one_bound
