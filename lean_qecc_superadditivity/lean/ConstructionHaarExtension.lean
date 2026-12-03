module
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.LinearAlgebra.UnitaryGroup

public section
namespace QECC.Construction
open MeasureTheory Function Set Topology

/-- Haar extension by a stabilizer. If a distribution of representatives and
Haar measure give the same orbit marginal, multiplying the representatives by
an independent Haar element of the stabilizer gives Haar expectations for every
continuous test. The orbit map only needs to have right stabilizer cosets as its
fibres; no measurable choice of a representative is assumed. -/
theorem haar_stabilizer_extension
    {G H B : Type*}
    [Group G] [MetricSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [CompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ ν : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (η : Measure H) [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (incl : H →* G) (hincl : Continuous incl)
    (orbit : G → B) (horbit : Continuous orbit) (hsurj : Surjective orbit)
    (hfib : ∀ g₁ g₂, orbit g₁ = orbit g₂ → ∃ h, g₂ = g₁ * incl h)
    (hcol : ν.map orbit = μ.map orbit) (f : G → ℝ) (hf : Continuous f) :
    (∫ g, ∫ h, f (g * incl h) ∂η ∂ν) = ∫ g, f g ∂μ := by
  let K (g : G) := ∫ h, f (g * incl h) ∂η
  have cont : Continuous (uncurry fun g h ↦ f (g * incl h)) :=
    hf.comp (continuous_fst.mul (hincl.comp continuous_snd))
  have hK : Continuous K := by
    simpa [K] using continuous_parametric_integral_of_continuous (μ := η) cont
      (isCompact_univ : IsCompact (univ : Set H))
  have const_fibre (g₁ g₂ : G) (h : orbit g₁ = orbit g₂) : K g₁ = K g₂ := by
    obtain ⟨k, rfl⟩ := hfib _ _ h
    exact (by simpa [K, mul_assoc] using
      (integral_mul_left_eq_self (μ := η) (fun h ↦ f (g₁ * incl h)) k).symm)
  let s := Function.surjInv hsurj
  let k : B → ℝ := K ∘ s
  have hcomp : k ∘ orbit = K := funext fun g ↦ const_fibre _ _ (Function.rightInverse_surjInv hsurj _)
  have hk : Continuous k := (IsQuotientMap.of_surjective_continuous hsurj horbit).continuous_iff.mpr
    (by rw [hcomp]; exact hK)
  have factor (ρ : Measure G) : (∫ b, k b ∂ρ.map orbit) = ∫ g, K g ∂ρ := by
    rw [integral_map horbit.aemeasurable hk.aestronglyMeasurable]
    exact integral_congr_ae <| Filter.Eventually.of_forall (congrFun hcomp)
  change (∫ g, K g ∂ν) = _
  rw [← factor ν, hcol, factor μ]
  have hI : Integrable (uncurry fun g h ↦ f (g * incl h)) (μ.prod η) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ g, ∫ h, f (g * incl h) ∂η ∂μ) = _
  rw [integral_integral_swap hI]
  simp [integral_mul_right_eq_self]

section MatrixOrbit
open Matrix
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ
local notation "G" => unitary M

/-- The right stabilizer of the vector whose column is prescribed. Taking
v to be the first computational basis vector is the first-column map. -/
@[expose] def columnStabilizer (v : d → ℂ) : Subgroup G where
  carrier := {u | (u : M) *ᵥ v = v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a:M) *ᵥ v = v at ha
    change (b:M) *ᵥ v = v at hb
    change ((a:M)*(b:M)) *ᵥ v = v
    rw [← mulVec_mulVec, hb, ha]
  inv_mem' := by
    intro a ha
    change (a:M) *ᵥ v = v at ha
    change ((a⁻¹:G):M) *ᵥ v = v
    have h : ((a⁻¹:G):M) * (a:M) = 1 := by
      rw [← Submonoid.coe_mul]; simp
    calc _ = ((a⁻¹:G):M) *ᵥ ((a:M) *ᵥ v) := congrArg _ ha.symm
         _ = v := by rw [mulVec_mulVec, h, one_mulVec]

theorem column_fibres_are_cosets (v : d → ℂ) (a b : G)
    (h : (a:M) *ᵥ v = (b:M) *ᵥ v) :
    ∃ k : columnStabilizer v, b = a*k.val := by
  let k := a⁻¹*b
  have hc : ((a⁻¹:G):M)*(a:M) = 1 := by rw [← Submonoid.coe_mul]; simp
  have hk : k ∈ columnStabilizer v := by
    change (((a⁻¹:G):M)*(b:M)) *ᵥ v = v
    rw [← mulVec_mulVec, ← h, mulVec_mulVec, hc, one_mulVec]
  exact ⟨⟨k,hk⟩, by simp [k]⟩

end MatrixOrbit

end QECC.Construction
