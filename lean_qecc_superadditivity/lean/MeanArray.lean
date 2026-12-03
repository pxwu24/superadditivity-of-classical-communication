module
public import MeanProduct
public import Mathlib.Probability.HasLaw
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Finset Set
noncomputable section
variable {I D : Type*} [Fintype I] [Fintype D]

/-- Flattening independent vector Gaussians gives a product law over every
scalar matrix entry. -/
theorem flatten_columns :
    HasLaw (fun Y : I → EuclideanSpace ℂ D ↦ fun p : I×D ↦ Y p.1 p.2)
      (Measure.pi (fun _ : I×D ↦ coordinateLaw)) (Measure.pi (fun _ : I ↦ standardLaw D)) := by
  have h := measurePreserving_pi (fun _ : I ↦ standardLaw D) (fun _ : I ↦ Measure.pi fun _ : D ↦ coordinateLaw)
    (fun _ ↦ independent_coordinates D)
  let ν := Measure.pi (fun _ : I ↦ Measure.pi fun _ : D ↦ coordinateLaw)
  have flatten : MeasurePreserving (fun Y : I → D → ℂ ↦ fun p : I×D ↦ Y p.1 p.2)
      ν (Measure.pi (fun _ : I×D ↦ coordinateLaw)) := by
    have hm : Measurable (fun Y : I → D → ℂ ↦ fun p : I×D ↦ Y p.1 p.2) := by fun_prop
    refine ⟨hm, (Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have pre : (fun Y : I → D → ℂ ↦ fun p : I×D ↦ Y p.1 p.2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i ↦ Set.univ.pi (fun d ↦ s (i,d))) := by
      ext z; simp [Set.mem_pi, Prod.forall]
    rw [pre, Measure.pi_pi]
    simp [Measure.pi_pi, Fintype.prod_prod_type]
  exact (flatten.comp h).hasLaw

/-- Interchanging the coordinate and vector labels gives the same full joint
law, with no independence assumption about the transposed copies. -/
theorem flatten_rows :
    HasLaw (fun Y : D → EuclideanSpace ℂ I ↦ fun p : I×D ↦ Y p.2 p.1)
      (Measure.pi (fun _ : I×D ↦ coordinateLaw)) (Measure.pi (fun _ : D ↦ standardLaw I)) := by
  have h := flatten_columns (I:=D) (D:=I)
  let e := Equiv.prodComm D I
  have flip : MeasurePreserving (fun z : D×I → ℂ ↦ fun p : I×D ↦ z (p.2,p.1))
      (Measure.pi (fun _ : D×I ↦ coordinateLaw)) (Measure.pi fun _ : I×D ↦ coordinateLaw) := by
    have hm : Measurable (fun z : D×I → ℂ ↦ fun p : I×D ↦ z (p.2,p.1)) := by fun_prop
    refine ⟨hm, (Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have pre : (fun z : D×I → ℂ ↦ fun p : I×D ↦ z (p.2,p.1)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun p ↦ s (p.2,p.1)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
        exact ⟨fun h d i ↦ h i d, fun h i d ↦ h d i⟩
    rw [pre, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
  exact flip.hasLaw.comp h

variable [DecidableEq I]
/-- Exact moment of the sum of m independent complex quadratic forms after
transposing the k independently sampled m-dimensional Gaussian vectors. -/
theorem array_mgf {W : Matrix I I ℂ} (hW : W.IsHermitian) (t : ℝ)
    (ht : ∀ i, t*hW.eigenvalues i < 1) :
    (∫ Y : I → EuclideanSpace ℂ D, Real.exp (t * ∑ d : D,
      quadratic W (WithLp.toLp 2 (fun i ↦ Y i d))) ∂Measure.pi fun _ : I ↦ standardLaw D) =
      (∏ i, (1-t*hW.eigenvalues i)⁻¹)^Fintype.card D := by
  let F := fun (z : I×D → ℂ) ↦ Real.exp (t * ∑ d : D, quadratic W (WithLp.toLp 2 (fun i ↦ z (i,d))))
  have mF : Measurable F := by
    unfold F quadratic; fun_prop
  have he := (flatten_columns (I:=I) (D:=D)).integral_comp mF.aestronglyMeasurable
  have he' := (flatten_rows (I:=I) (D:=D)).integral_comp mF.aestronglyMeasurable
  refine he.trans (he'.symm.trans ?_)
  change (∫ y : D → EuclideanSpace ℂ I, Real.exp (t * ∑ d, quadratic W (y d))
    ∂Measure.pi (fun _ : D ↦ standardLaw I)) = _
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun v ↦ Real.exp (t * quadratic W v)), gaussian_quadratic_mgf hW t ht]

#print axioms array_mgf
end
end QECMean
