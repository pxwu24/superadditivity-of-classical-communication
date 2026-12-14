import FiveQubit.FinalFoldCore

/-! The sixty Kraus operators and their tensor square. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates
open scoped Kronecker ComplexOrder

abbrev Index := Env × Bool

theorem card_Index : Fintype.card Index = 60 := by
  simp [Index,Env,Gates.Flag,F,ZMod.card,Fintype.card_prod]

def op (p : Index) : Matrix Output Five ℂ := K p.1 * foldK p.2

theorem op_label (p : Env) : op (p,false) = K p * embedᴴ := by
  simp [op,accepts]

theorem op_high (p : Env) : op (p,true) = op (p,false) * R := by
  rw [op_label, Matrix.mul_assoc, restrict_R]
  rfl

theorem op_complete : ∑ p, (op p)ᴴ * op p = 1 := by
  have h (z : Env) (i : Bool) :
      (op (z,i))ᴴ * op (z,i) = (foldK i)ᴴ * ((K z)ᴴ * K z) * foldK i := by
    simp only [op, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, kraus_complete, Matrix.mul_one,
    foldK_complete]

theorem physical_one (ρ : State Five) :
    (phi ρ).mat = ∑ p, op p * ρ.mat * (op p)ᴴ := by
  rw [phi, active_eq, activeChannel,Fintype.sum_prod_type
    (fun p : Index => op p * ρ.mat * (op p)ᴴ)]
  simp only [fold, applyK, Matrix.mul_sum, Matrix.sum_mul, op, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

def channelTensor (ρ : Matrix Ten Ten ℂ) : Matrix (Output × Output) (Output × Output) ℂ :=
  ∑ p : Index, ∑ q : Index, (op p ⊗ₖ op q) * ρ * (op p ⊗ₖ op q)ᴴ

theorem channelTensor_eq (ρ : State Ten) :
    pairChannel (fold₂ ρ).mat = channelTensor ρ.mat := by
  have h (z w : Env) (i j : Bool) :
      (K z ⊗ₖ K w) * (foldK₂ (i,j) * ρ.mat * (foldK₂ (i,j))ᴴ) * (K z ⊗ₖ K w)ᴴ =
      (op (z,i) ⊗ₖ op (w,j)) * ρ.mat * (op (z,i) ⊗ₖ op (w,j))ᴴ := by
    simp only [op, foldK₂, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have p (f : Index → Matrix (Output × Output) (Output × Output) ℂ) :
      (∑ x, f x) = ∑ z : Env, ∑ i : Bool, f (z,i) := Fintype.sum_prod_type f
  have p₂ (f : Bool × Bool → Matrix Joint Joint ℂ) :
      (∑ x, f x) = ∑ i, ∑ j, f (i,j) := Fintype.sum_prod_type f
  simp only [pairChannel, channelTensor, fold₂, applyK, p, p₂, Matrix.mul_sum, Matrix.sum_mul, h]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem physical_two (ρ : State Ten) :
    (phi₂ ρ).mat = (channelTensor ρ.mat).submatrix packOutput packOutput := by
  rw [phi₂,paired,pair_channel_eq,channelTensor_eq]

theorem achieved : info phi₂ (Ensemble.uniform inputs) = Real.log 5 / Real.log 2 := by
  have hw (w : Site) : phi₂ (inputs w) = paired (word w) := by
    rw [phi₂,inputs,fold₂_encode₂]
  have he (w : Site) : (phi₂ (inputs w)).entropy = 2 * Real.log 6 + Real.log 5 := by
    rw [hw,word_entropy]
  have ha : average phi₂ (Ensemble.uniform inputs) =
      average paired (Ensemble.uniform word) := by
    apply State.ext
    change ∑ w : Site, (Fintype.card Site : ℝ)⁻¹ • (phi₂ (inputs w)).mat =
      ∑ w : Site, (Fintype.card Site : ℝ)⁻¹ • (paired (word w)).mat
    simp only [hw]
  rw [info_uniform _ _ he,ha,average_entropy]
  ring

variable {X Y I : Type} [Fintype I] [DecidableEq I]

/- A channel preceded by a surjection realizes exactly the same states. -/
omit [DecidableEq I] in
theorem range_surj (N : Y → State I) (f : X → Y) (hf : Function.Surjective f) :
    Set.range (N ∘ f) = Set.range N := by
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,rfl⟩

theorem min_surj (N : Y → State I) (f : X → Y) (hf : Function.Surjective f) :
    minOutput (N ∘ f) = minOutput N := by
  unfold minOutput
  apply congrArg sInf
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,rfl⟩

def relabel (E : Ensemble X) (f : X → Y) : Ensemble Y :=
  ⟨E.J,E.finite,E.p,E.nonneg,E.normalized,f ∘ E.msg⟩

theorem chi_surj (N : Y → State I) (f : X → Y) (hf : Function.Surjective f) :
    chi (N ∘ f) = chi N := by
  unfold chi
  apply congrArg sSup
  ext s
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨relabel E f,rfl⟩
  · rintro ⟨E,rfl⟩
    refine ⟨relabel E (Function.surjInv hf), ?_⟩
    change info N (relabel (relabel E (Function.surjInv hf)) f) = info N E
    have he : relabel (relabel E (Function.surjInv hf)) f = E := by
      have hm : f ∘ (Function.surjInv hf ∘ E.msg) = E.msg :=
        funext (fun j => Function.surjInv_eq hf (E.msg j))
      unfold relabel
      simp only [hm]
    rw [he]

def active (ρ : State Site) := State.flagged (single ρ)

theorem min_one_eq : minOutput phi = minOutput FiveQubit.phi :=
  (min_surj active fold fold_onto).trans (min_surj active restrict32 restrict32_onto).symm

theorem min_two_eq : minOutput phi₂ = minOutput FiveQubit.phi₂ :=
  (min_surj paired fold₂ fold₂_onto).trans
    (min_surj paired reset₂ (fun ρ => ⟨encode₂ ρ, reset₂_encode₂ ρ⟩)).symm

theorem chi_one_eq : chi phi = chi FiveQubit.phi :=
  (chi_surj active fold fold_onto).trans (chi_surj active restrict32 restrict32_onto).symm

theorem chi_two_eq : chi phi₂ = chi FiveQubit.phi₂ :=
  (chi_surj paired fold₂ fold₂_onto).trans
    (chi_surj paired reset₂ (fun ρ => ⟨encode₂ ρ, reset₂_encode₂ ρ⟩)).symm

end FiveQubit.Fold
