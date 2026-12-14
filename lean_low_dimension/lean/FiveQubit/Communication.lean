import FiveQubit.State

/-!
# Holevo information and minimum output von Neumann entropy

Input letters can range over any type X. Below X will consist of *all*
density matrices. The optimization includes every finite input ensemble.
Entropy is in nats and Holevo information is in bits.
-/

namespace FiveQubit
open Finset Real
noncomputable section

structure Ensemble (X : Type) where
  J : Type
  finite : Fintype J
  p : J → ℝ
  nonneg : ∀ j, 0 ≤ p j
  normalized : @Finset.sum J ℝ _ (@Finset.univ J finite) p = 1
  msg : J → X

attribute [instance] Ensemble.finite

variable {X I : Type} [Fintype I] [DecidableEq I]

def Ensemble.singleton (x : X) : Ensemble X :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => x⟩

def Ensemble.uniform {J : Type} [Fintype J] [Nonempty J] (f : J → X) : Ensemble X where
  J := J
  finite := inferInstance
  p := fun _ => (Fintype.card J : ℝ)⁻¹
  nonneg := fun _ => by positivity
  normalized := by simp [nsmul_eq_mul]
  msg := f

def average (N : X → State I) (E : Ensemble X) :=
  State.blend E.p E.nonneg E.normalized (N ∘ E.msg)

def info (N : X → State I) (E : Ensemble X) : ℝ :=
  ((average N E).entropy - ∑ j, E.p j * (N (E.msg j)).entropy) / Real.log 2

def chi (N : X → State I) : ℝ := sSup (Set.range (info N))

def minOutput (N : X → State I) : ℝ := sInf (Set.range fun x => (N x).entropy)

theorem minOutput_le (N : X → State I) (x : X) : minOutput N ≤ (N x).entropy := by
  refine csInf_le ?_ (Set.mem_range_self x)
  exact ⟨0, by rintro _ ⟨y,rfl⟩; exact State.entropy_nonneg _⟩

theorem le_minOutput (N : X → State I) (x : X) {b : ℝ}
    (h : ∀ y, b ≤ (N y).entropy) : b ≤ minOutput N := by
  refine le_csInf ⟨_,Set.mem_range_self x⟩ ?_
  rintro _ ⟨y,rfl⟩
  exact h y

theorem info_le [Nonempty I] (N : X → State I) (E : Ensemble X)
    {b : ℝ} (h : ∀ y, b ≤ (N y).entropy) :
    info N E ≤ (log (Fintype.card I) - b) / log 2 := by
  have ha := (average N E).entropy_le (Fintype.card I) (by positivity) rfl
  have hb : b ≤ ∑ j, E.p j * (N (E.msg j)).entropy := by
    calc
      b = ∑ j, E.p j * b := by rw [← sum_mul, E.normalized, one_mul]
      _ ≤ _ := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h (E.msg j)) (E.nonneg j))
  exact div_le_div_of_nonneg_right (sub_le_sub ha hb) (log_nonneg (by norm_num))

theorem chi_le [Nonempty I] (N : X → State I) (x : X) {b : ℝ}
    (h : ∀ y, b ≤ (N y).entropy) :
    chi N ≤ (log (Fintype.card I) - b) / log 2 := by
  refine csSup_le ⟨_,Set.mem_range_self (Ensemble.singleton x)⟩ ?_
  rintro _ ⟨E,rfl⟩
  exact info_le N E h

theorem info_le_chi [Nonempty I] (N : X → State I) (E : Ensemble X) :
    info N E ≤ chi N := by
  refine le_csSup ?_ (Set.mem_range_self E)
  refine ⟨(log (Fintype.card I) - 0) / log 2, ?_⟩
  rintro _ ⟨A,rfl⟩
  exact info_le N A (fun y => (N y).entropy_nonneg)

theorem info_uniform {J : Type} [Fintype J] [Nonempty J] (N : X → State I)
    (msg : J → X) {s : ℝ} (h : ∀ j, (N (msg j)).entropy = s) :
    info N (Ensemble.uniform msg) =
      ((average N (Ensemble.uniform msg)).entropy - s) / log 2 := by
  let E := Ensemble.uniform msg
  have hi : ∀ i, (N (E.msg i)).entropy = s := h
  change info N E = ((average N E).entropy - s) / log 2
  simp only [info, hi, ← sum_mul, E.normalized, one_mul]

end
end FiveQubit
