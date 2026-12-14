import FiveQubit.Communication

/-!
# The variational argument for a Weyl orbit

No minimizing input is assumed to exist. The conclusion follows by
comparing finite ensembles with the infimum of the output entropy.
-/
namespace FiveQubit
open Finset Real
noncomputable section
variable {X I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def OrbitProperty (N : X → State I) : Prop :=
  ∀ x, ∃ E : Ensemble X, average N E = State.mixed I ∧
    ∀ j, (N (E.msg j)).entropy = (N x).entropy

theorem chi_of_orbit (N : X → State I) (x₀ : X) (h : OrbitProperty N) :
    chi N = (log (Fintype.card I) - minOutput N) / log 2 := by
  refine le_antisymm (chi_le N x₀ (minOutput_le N)) ?_
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog, sub_le_comm]
  apply le_minOutput N x₀
  intro x
  obtain ⟨E,ha,he⟩ := h x
  have ht := info_le_chi N E
  unfold info at ht
  simp only [ha,State.mixed_entropy,he,← sum_mul,E.normalized,one_mul] at ht
  rw [div_le_iff₀ hlog] at ht
  linarith only [ht]

omit [Nonempty I] in
/-- A constant shift of the infimum does not require a compactness argument. -/
theorem shifted_inf {Y : Type} (x : X) (r : X → Y) (hr : Function.Surjective r)
    (N : X → State I) (f : Y → ℝ) (h0 : ∀ y, 0 ≤ f y)
    (a : ℝ) (h : ∀ x, (N x).entropy = a + f (r x)) :
    minOutput N = a + sInf (Set.range f) := by
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    exact h0 _
  apply le_antisymm
  · rw [← sub_le_iff_le_add']
    apply le_csInf ⟨_, Set.mem_range_self (r x)⟩
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hr y
    have hv := minOutput_le N z
    rw [h z] at hv
    linarith
  · apply le_minOutput N x
    intro y
    rw [h]
    exact add_le_add_right (csInf_le hb (Set.mem_range_self _)) _

end
end FiveQubit
