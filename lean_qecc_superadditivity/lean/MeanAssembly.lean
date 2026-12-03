import MeanContinuity
import MeanDimension
import DetectorInstance

open MeasureTheory QECDetector
open scoped QECMean
noncomputable section
namespace QECMean
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
local notation "G" => unitary (Matrix D D ℂ)
local notation "Ψ" => Fin 32 → I → G

/-- Lemma 3 of the paper for the concrete normalized product Haar law and its
displayed objective. Both matrix and error labels can be any finite sets of
the published cardinalities. -/
theorem haar_mean_of_angular (hD : Fintype.card D = 2^44) (hI : Fintype.card I = 2^17)
    (ang : (∫ Q : Ψ, angularMoment Q ∂jointLaw (haarLaw D)) ≤
      Real.exp (32*(Fintype.card D:ℝ)*(-Real.log (1-2/9)-2/9))) :
    (∫ Q : Ψ, objective Q ∂jointLaw (haarLaw D)) < 2/(10:ℝ)^12 := by
  have hm : 1 < Fintype.card D := by rw [hD]; norm_num
  haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp hm
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hI]; norm_num)
  let μ := haarLaw D
  have ai := integrable_angularMoment (I:=I) μ
  have tr := mean_trace_of_dimension (I:=I) 44 hD μ
  have ti := integrable_trace_of_dimension (I:=I) 44 hD μ
  let m := Fintype.card D
  let k := Fintype.card I
  have hm1 : 1 ≤ m := hm.le
  have hk : (k:ℝ)^2=(m:ℝ)/1024 := by norm_num [k,m,hI,hD]
  have hp := QECBudget.construction_truncation m hm1
  have he : testPoly m 0.287 = QECBudget.evenSum (16*m) (0.287*(64/9)*((m:ℝ)-1)) := by
    unfold testPoly theta; congr 1; ring
  have hf := first_term_bound hm1 hk (testPoly m 0.287) (∫ Q : Ψ, angularMoment Q ∂jointLaw μ)
    (he ▸ hp) ang
  unfold objective
  rw [integral_add (ai.const_mul _) (ti.const_mul _), integral_const_mul, integral_const_mul, tr]
  apply QECBudget.haar_mean_budget
  · simpa only [m,k,hD,hI,Nat.cast_pow,Nat.cast_ofNat] using hf
  · rw [hD,hI]; norm_num

theorem integrable_objective (hD : Fintype.card D = 2^44) (hI : Fintype.card I = 2^17) :
    Integrable (fun Q : Ψ ↦ objective Q) (jointLaw (haarLaw D)) := by
  haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hD]; norm_num)
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hI]; norm_num)
  have ai := integrable_angularMoment (I:=I) (haarLaw D)
  have ti := integrable_trace_of_dimension (I:=I) 44 hD (haarLaw D)
  exact (ai.const_mul _).add (ti.const_mul _)

end QECMean