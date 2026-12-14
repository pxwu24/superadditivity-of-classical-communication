import FiveQubit.FinalFoldRate
import FiveQubit.FinalGeneral

/-! Reduction of the conditional entropy optimization to normalized vectors. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates

abbrev UnitVector (n : ℕ) := {v : InN n → ℂ // (Dual.projector v).trace = 1}

def sPure (n : ℕ) := sInf (Set.range (fun v : UnitVector n =>
    avgS (branches (General.vector v.val v.property))))

theorem conditional_entropy {n : ℕ} (ρ : State (InN n)) :
    (uses n K kraus_complete ρ).entropy = n * Real.log 6 + avgS (branches ρ) := by
  rw [← entropy_reorder _ _ _ (flagged_uses ρ), State.entropy_flagged]
  have h : Real.log (Fintype.card (FlagsN n)) = n * Real.log 6 := by
    simp only [FlagsN,Fintype.card_fun,Gates.Flag,ZMod.card,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [h]
  rfl

theorem sN_pure (n : ℕ) : sN n = sPure n := by
  let N := uses n K kraus_complete
  let f := fun v : UnitVector n => avgS (branches (General.vector v.val v.property))
  have hn : (Set.range f).Nonempty := by
    obtain ⟨v,hv,_⟩ := (State.mixed (InN n)).decomposition
    exact ⟨_,Set.mem_range_self (f := f) ⟨v 0,hv 0⟩⟩
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,rfl⟩
    exact avgS_nonnegative _
  suffices h : (n : ℝ) * Real.log 6 + sN n = n * Real.log 6 + sPure n from add_left_cancel h
  rw [← min_active_n]
  apply le_antisymm
  · rw [← sub_le_iff_le_add']
    apply le_csInf hn
    rintro _ ⟨v,rfl⟩
    rw [sub_le_iff_le_add']
    exact (minOutput_le N (General.vector v.val v.property)).trans_eq (conditional_entropy _)
  · apply le_minOutput _ (State.mixed _)
    intro ρ
    obtain ⟨v,hv,he⟩ := ρ.decomposition
    let s := fun i => N (General.vector (v i) (hv i))
    have hr : N ρ = State.blend ρ.eig ρ.eig_nonneg ρ.eig_sum s := by
      apply State.ext
      simp only [N,s,uses,applyK,State.blend,General.vector,Dual.projector,he,
        Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
      rw [sum_comm]
    have hp (i : InN n) : n * Real.log 6 + sPure n ≤ (s i).entropy := by
      unfold s N
      rw [conditional_entropy]
      exact add_le_add le_rfl (csInf_le hb (Set.mem_range_self (f := f) ⟨v i,hv i⟩))
    change _ ≤ (N ρ).entropy
    rw [hr]
    refine le_trans ?_ (State.entropy_blend _ _ _ _)
    let l := n * Real.log 6 + sPure n
    calc
      l = ∑ i, ρ.eig i * l := by rw [← sum_mul,ρ.eig_sum,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (ρ.eig_nonneg i)

theorem chi_nats_pure (n : ℕ) :
    chi (tensorChannel n) * Real.log 2 = n * Real.log 5 - sPure n := by
  rw [chi_nats,sN_pure]

end FiveQubit.Fold
