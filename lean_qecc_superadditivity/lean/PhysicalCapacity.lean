import DecemberThree
import TwoCapacityRates

/-! Corollary 1 for the particular array selected by the manuscript.
The information quantity here is the limiting regularized Holevo information. -/
namespace QECPaper
open Matrix QECVerification QECDetector QECReal QECShor.FlagTensor QECPauli QECC.Construction
open scoped Matrix
noncomputable section

/-- Transport along the cardinality of the five-check register only relabels its basis. -/
@[irreducible] def paperRates {n d : ℕ} [NeZero d] (hn : n=2^50)
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) : Prop := by
  subst n
  exact RateAdvantage (flagFamily (W 50) (dataFamily U J)) (dress_complete _ _ (data_complete U J hJ)) ∧
    RateAdvantage (flagFamily (W 17) (labelFamily U J)) (dress_complete _ _ (labelFamily_complete U J hJ))

theorem paper_rates_of_defect {n d : ℕ} [NeZero d] (hn : n=2^50)
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1)
    (ru : ∀ i,(U i : Physical n).map star=U i) (rp : (J*Jᴴ).map star=J*Jᴴ)
    (hd : d=2^45) (defect : codeDefect U J≤0.433) : paperRates hn U J hJ := by
  subst n
  unfold paperRates
  exact ⟨data_regularized_from_defect (b:=50) U J hJ ru rp rfl hd defect,
    label_regularized_from_defect (b:=50) U J hJ ru rp rfl hd defect⟩

theorem physical_register_size : nReg Mask HalfData = 2^50 := by
  simp [nReg,Mask,HalfData,Fintype.card_pi]

private instance register_neZero (D : Type*) [Fintype D] [Nonempty D] : NeZero (dReg D) := ⟨Fintype.card_ne_zero⟩

theorem arbitrary_circuit_rates {A D : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (q : A → ErrorIndex → unitary (Matrix D D ℂ)) (F : A → Matrix (D ⊕ D) (D ⊕ D) ℂ)
    (hF : ∀ a,(F a)ᴴ * F a=1) (realF : ∀ a,(F a).map (starRingEnd ℂ)=F a)
    (hn : nReg A D=2^50) (hd : dReg D=2^45)
    (hh : codeDefect (circuitUnitary q F hF) (circuitEncoder F) ≤ 0.433) :
    paperRates hn (circuitUnitary q F hF) (circuitEncoder F) (circuitEncoder_isometry F hF) := by
  have hr := circuit_realities q F hF realF
  exact paper_rates_of_defect hn (circuitUnitary q F hF) (circuitEncoder F)
    (circuitEncoder_isometry F hF) hr.1 hr.2 hd hh

def actualRates (q : ArrayQ) : Prop :=
  paperRates physical_register_size (circuitUnitary q physicalFlip physicalFlip_isometry)
    (circuitEncoder physicalFlip) (circuitEncoder_isometry physicalFlip physicalFlip_isometry)

theorem physical_rates_of_paper_defect (q : ArrayQ) (hq : paperDefect q ≤ 0.433) : actualRates q := by
  have hd : dReg HalfData = 2^45 := by simp [dReg,HalfData]
  exact arbitrary_circuit_rates q physicalFlip physicalFlip_isometry physicalFlip_real
    physical_register_size hd ((paperDefect_is_physical q).trans_le hq)

theorem december3_regularized_rates : actualRates chosenArray :=
  physical_rates_of_paper_defect chosenArray december3_deterministic_channel.1

#print axioms december3_regularized_rates
end
end QECPaper
