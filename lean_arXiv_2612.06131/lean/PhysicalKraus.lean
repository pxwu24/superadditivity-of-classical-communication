import DressedWords
import LabelHolevo

/-! Normalized Kraus families for both displayed channels, before and
after adding the classical Pauli key. -/
namespace QECShor.FlagTensor
open Matrix Finset QECPaper QECVerification QECC.Tensor QECC.LabelOutput QECPauli
open scoped Matrix ComplexOrder
noncomputable section
variable {n d k : ℕ} [NeZero n] [NeZero k] [NeZero d]

def dataFamily (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) :=
  absorb (testWeight (I:=Fin k) (N:=Fin n)) (testOperator (fun i => (U i : Physical n)) (J*Jᴴ))

def labelFamily (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) :=
  absorb (fun _ => ((k:ℝ)⁻¹)) (labelKraus (fun i => (U i : Physical n)) (J*Jᴴ))

theorem data_complete (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) :
    ∑ j,(dataFamily U J j)ᴴ*dataFamily U J j=1 := by
  apply absorb_complete
  · rintro (j|j) <;> simp [testWeight]
  · exact test_complete _ (fun i => Unitary.coe_star_mul_self (U i)) _ (projection_props J hJ).1
      (projection_props J hJ).2.1 (by simp [NeZero.pos n]) (by simp [NeZero.pos k])

theorem labelFamily_complete (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) :
    ∑ j,(labelFamily U J j)ᴴ*labelFamily U J j=1 := by
  apply absorb_complete
  · intros; positivity
  · simpa only [← Finset.smul_sum,Fintype.card_fin] using
      label_complete _ (fun i => Unitary.coe_star_mul_self (U i)) _ (projection_props J hJ).1
        (projection_props J hJ).2.1 (by simp [NeZero.pos k])

theorem data_action (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (X : Physical n) :
    ∑ j,dataFamily U J j * X * (dataFamily U J j)ᴴ = krausMap (fun i => (U i : Physical n)) (J*Jᴴ) X := by
  have hn (j : TestIndex (Fin k) (Fin n)) : 0≤testWeight j := by cases j <;> simp [testWeight]
  exact sum_congr rfl (fun j _ => absorb_operator _ _ hn j X)

theorem label_action (U : Fin k → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) (X : Physical n) :
    ∑ j,labelFamily U J j * X * (labelFamily U J j)ᴴ = labelChannel (fun i => (U i : Physical n)) (J*Jᴴ) X := by
  rw [labelChannel_kraus _ _ _ (projection_props J hJ).1 (projection_props J hJ).2.1,Fintype.card_fin,Finset.smul_sum]
  exact sum_congr rfl (fun j _ => absorb_operator _ _ (fun _ => by positivity) j X)

#print axioms data_complete
#print axioms labelFamily_complete
end
end QECShor.FlagTensor
