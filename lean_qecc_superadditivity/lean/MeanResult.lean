import MeanMoment
import MeanAssembly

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
theorem haar_mean (hD : Fintype.card D = 2^44) (hI : Fintype.card I = 2^17) :
    (∫ Q : Ψ, objective Q ∂jointLaw (haarLaw D)) < 2/(10:ℝ)^12 := by
  have hm : 1 < Fintype.card D := by rw [hD]; norm_num
  haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp hm
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hI]; norm_num)
  let μ := haarLaw D
  have ang := haar_angular_bound (I:=I) μ hm
  exact haar_mean_of_angular hD hI ang

/-- The quantitative expectation supplies an actual family satisfying the
strict detector threshold. -/
theorem exists_small_objective (hD : Fintype.card D = 2^44) (hI : Fintype.card I = 2^17) :
    ∃ Q : Ψ, objective Q < 2/(10:ℝ)^12 := by
  by_contra! h
  have hmean := integral_mono (integrable_const (μ:=jointLaw (I:=I) (haarLaw D)) (2/(10:ℝ)^12))
    (integrable_objective hD hI) h
  exact (not_le_of_gt (haar_mean hD hI)) (by simpa using hmean)

#print axioms haar_mean
#print axioms exists_small_objective
end QECMean