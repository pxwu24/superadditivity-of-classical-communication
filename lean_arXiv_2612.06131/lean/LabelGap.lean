import PhysicalHolevo
import TensorLabelMinimum

/-! A numerical entropy-gap certificate for the physical-channel variant
whose output consists of the 17 error-label qubits. For real errors its
conjugate Kraus family is exactly the original family. -/
namespace QECC.LabelOutput
open Matrix Finset QECPaper QECVerification QECNumbers
open scoped Matrix ComplexOrder Kronecker
noncomputable section
variable {n d : ℕ} [NeZero n] [NeZero d]

theorem fifty_qubit_label_gap (U : Fin (2^17) → unitary (Physical n))
    (J : Matrix (Fin n) (Fin d) ℂ) (hJ : Jᴴ*J=1) (hn : n=2^50) (hd : d=2^45)
    (bound : codeDefect U J ≤ 0.433) :
    gapBound ≤ 2*labelMinimum U J hJ -
      labelProductMinimum (fun i => (U i:Physical n)) (fun i => Unitary.coe_star_mul_self (U i))
        (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1 (by positivity) := by
  let P := J*Jᴴ
  have hr : (d:ℝ)/n = 1/32 := by rw [hd,hn]; norm_num
  have hs := (label_minimum_bounds U J hJ).2 0.433 bound (by norm_num)
  have hg : QECSpectrum.g (-0.433) = loss 0.433 := by simp [QECSpectrum.g,loss,sub_eq_add_neg,add_comm]
  rw [hg] at hs
  have hp := label_product_minimum_bound (fun i => (U i:Physical n)) (fun i => Unitary.coe_star_mul_self (U i))
    (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1 (d := (d:ℝ))
    (by exact_mod_cast NeZero.pos d) (projection_props J hJ).2.2
    (by simp [NeZero.pos n]) (by simp)
    (by simp only [Fintype.card_fin,hr,Nat.cast_pow,Nat.cast_ofNat]; norm_num)
  change _ ≤ 2*Real.log _ - _ at hp
  simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,hr] at hp hs
  unfold gapBound binaryD
  linarith

theorem real_label_kraus {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
    (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (hu : ∀ i,(U i).map star=U i) (hp : P.map star=P)
    (s : LabelIndex N I) : (labelKraus U P s).map star = labelKraus U P s := by
  cases s with
  | inl z =>
    ext i j
    change ((U i * P).map star) z j = (U i * P) z j
    have hm : (U i * P).map star = (U i).map star * P.map star := Matrix.map_mul (f:=starRingEnd ℂ)
    rw [hm,hu,hp]
  | inr z =>
    obtain ⟨a,b⟩ := z
    have hE : (Matrix.single a b (1:ℂ)).map star = Matrix.single a b 1 := by
      ext x y; simp [Matrix.single,Matrix.of_apply,apply_ite]
    have hQ : ((1-P) : Matrix N N ℂ).map star = 1-P := by
      ext x y
      have hh := congrFun (congrFun hp x) y
      simp only [Matrix.map_apply,Matrix.sub_apply,star_sub,Matrix.one_apply,apply_ite,star_one,star_zero] at hh ⊢
      rw [hh]
    change (Matrix.single a b (1:ℂ)*(1-P)).map star = _
    calc
      _ = (Matrix.single a b (1:ℂ)).map star * (1-P).map star := Matrix.map_mul (f:=starRingEnd ℂ)
      _ = Matrix.single a b (1:ℂ) * (1-P) := congrArg₂ (·*·) hE hQ

theorem label_ordinary_square {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
    (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (hu : ∀ i,(U i).map star=U i) (hp : P.map star=P)
    (ρ : Matrix (N×N) (N×N) ℂ) :
    labelTensor U P ρ = ((Fintype.card I:ℝ)^2)⁻¹ • ∑ s, ∑ t,
      let K := labelKraus U P t ⊗ₖ labelKraus U P s
      K * ρ * Kᴴ := by simp only [labelTensor,real_label_kraus U P hu hp]

#print axioms fifty_qubit_label_gap
#print axioms real_label_kraus
end
end QECC.LabelOutput
