module
public import ConstructionRotations
public import ConstructionPhases
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QECC.Construction
open Finset MeasureTheory

/-- Product quadrature for mixed gate coordinates. The nodes may have
different types and lengths, as for phases versus rotation parameters.
A finite sum of separated monomials integrates exactly whenever each local
moment agrees. The formula includes the weights of every leaf. -/
theorem joint_list_exact {J K : Type*} [Fintype J] [DecidableEq J]
    {X F : J → Type*} [∀ j, Fintype (F j)] [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)]
    (node : ∀ j, F j → X j) (weight : ∀ j, F j → ℝ)
    (s : Finset K) (c : K → ℂ) (f : K → ∀ j, X j → ℂ)
    (intg : ∀ k ∈ s, ∀ j, Integrable (f k j) (μ j))
    (local_exact : ∀ k ∈ s, ∀ j, (∑ u, (weight j u : ℂ) * f k j (node j u)) = ∫ x, f k j x ∂μ j) :
    (∑ u : ∀ j, F j, (∏ j, (weight j (u j) : ℂ)) *
      ∑ k ∈ s, c k * ∏ j, f k j (node j (u j))) =
    ∫ x : ∀ j, X j, ∑ k ∈ s, c k * ∏ j, f k j (x j) ∂Measure.pi μ := by
  classical
  rw [integral_finsetSum _ (fun k hk ↦ (Integrable.fintype_prod_dep (intg k hk)).const_mul (c k))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  simp_rw [← local_exact k hk]
  have factor := Finset.prod_univ_sum (fun j ↦ (Finset.univ : Finset (F j)))
    (fun j u ↦ (weight j u : ℂ) * f k j (node j u))
  simp only [Fintype.piFinset_univ] at factor
  rw [factor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib]
  ring

end QECC.Construction
