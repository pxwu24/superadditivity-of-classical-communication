module
public import ConstructionHaarExtension
public import ConstructionColumnBlocks
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

public section
noncomputable section
namespace QECC.Construction
open Set Matrix MeasureTheory
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ
local notation "G" => unitary M

local instance matrixMeasurable : MeasurableSpace M := borel M
local instance matrixBorel : BorelSpace M := ⟨rfl⟩
local instance matrixMetrizable : TopologicalSpace.MetrizableSpace M :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (d → d → ℂ))
local instance matrixSecondCountable : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (d → d → ℂ))
local instance unitaryMetrizable : TopologicalSpace.MetrizableSpace G :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace
local instance unitaryMetric : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G

local instance compact_unitary_matrix : CompactSpace G := by
  let K : Set M := univ.pi fun _ ↦ univ.pi fun _ ↦ Metric.closedBall (0:ℂ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0:ℂ) 1
  apply isCompact_iff_compactSpace.mp
  apply hK.of_isClosed_subset isClosed_unitary
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

/-- The column with its natural range topology, avoiding a separate transitivity
assumption. For the first basis vector this is the orbit of the first column. -/
def columnOrbit (v : d → ℂ) (U : G) :
    Set.range (fun V : G ↦ (V:M) *ᵥ v) := ⟨(U:M) *ᵥ v, U,rfl⟩

/-- Concrete unitary version of the Haar extension step. An independent
uniform stabilizer randomizes the remaining columns. Matching the marginal
law of the prescribed column is enough. -/
theorem column_haar_extension (v : d → ℂ) (μ ν : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (η : Measure (columnStabilizer v)) [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (hcol : ν.map (columnOrbit v) = μ.map (columnOrbit v))
    (f : G → ℝ) (hf : Continuous f) :
    (∫ g, ∫ h : columnStabilizer v, f (g * h.val) ∂η ∂ν) = ∫ g, f g ∂μ := by
  have hc : Continuous (fun g : G ↦ (g:M) *ᵥ v) :=
    continuous_subtype_val.matrix_mulVec continuous_const
  have hclosed : IsClosed (columnStabilizer v : Set G) := isClosed_eq hc continuous_const
  let _ : CompactSpace (columnStabilizer v) := isCompact_iff_compactSpace.mp hclosed.isCompact
  apply haar_stabilizer_extension μ ν η (columnStabilizer v).subtype continuous_subtype_val
    (columnOrbit v) (hc.subtype_mk _) _ _ hcol f hf
  · rintro ⟨_, g, rfl⟩; exact ⟨g,rfl⟩
  · intro g₁ g₂ h
    exact column_fibres_are_cosets v g₁ g₂ (congrArg Subtype.val h)

local notation "M₁" => Matrix (Unit ⊕ d) (Unit ⊕ d) ℂ
local notation "G₁" => unitary M₁
local notation "e₀" => (Pi.single (Sum.inl () : Unit ⊕ d) (1:ℂ) : Unit ⊕ d → ℂ)

@[expose] noncomputable def complementInclusion : G →* G₁ where
  toFun V := ⟨fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (V:M), by
    constructor
    · change (fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _ = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simpa [fromBlocks_one] using congrArg (fun Z : M ↦ fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Z)
        (show (V:M)ᴴ * (V:M) = 1 from Unitary.coe_star_mul_self V)
    · change fromBlocks _ _ _ _ * (fromBlocks _ _ _ _)ᴴ = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simpa [fromBlocks_one] using congrArg (fun Z : M ↦ fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 Z)
        (show (V:M) * (V:M)ᴴ = 1 from Unitary.coe_mul_star_self V)⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' V W := by
    apply Subtype.ext
    change fromBlocks _ _ _ ((V:M)*(W:M)) = fromBlocks _ _ _ _ * fromBlocks _ _ _ _
    rw [fromBlocks_multiply]
    simp

private theorem continuous_complementInclusion : Continuous (complementInclusion : G → G₁) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  rcases i with _ | i <;> rcases j with _ | j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_subtype_val : Continuous fun g : G ↦ (g : M)).matrix_elem i j

/-- The precise recursive Haar step used by the paper: take any law ν whose
first column has the Haar first-column law, then multiply on the right by
1 ⊕ V for an independent Haar V on the remaining coordinates. -/
theorem recursive_unitary_haar (μ ν : Measure G₁) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (η : Measure G) [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (hcol : ν.map (columnOrbit e₀) = μ.map (columnOrbit e₀))
    (f : G₁ → ℝ) (hf : Continuous f) :
    (∫ S, ∫ V : G, f (S * complementInclusion V) ∂η ∂ν) = ∫ U, f U ∂μ := by
  have hc : Continuous (fun g : G₁ ↦ (g:M₁) *ᵥ e₀) :=
    continuous_subtype_val.matrix_mulVec continuous_const
  apply haar_stabilizer_extension μ ν η complementInclusion continuous_complementInclusion (columnOrbit e₀) (hc.subtype_mk _)
    _ _ hcol f hf
  · rintro ⟨_, g, rfl⟩; exact ⟨g,rfl⟩
  · intro g₁ g₂ h
    obtain ⟨V, hV⟩ := equal_first_column_block_factor g₁ g₂ (congrArg Subtype.val h)
    exact ⟨V, Subtype.ext hV⟩

/-- Equality of the full probability laws, as a statement about pushforwards
of product measures rather than just test functions. -/
theorem recursive_unitary_haar_law (μ ν : Measure G₁) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsMulRightInvariant]
    (η : Measure G) [IsProbabilityMeasure η] [η.IsMulLeftInvariant]
    (hcol : ν.map (columnOrbit e₀) = μ.map (columnOrbit e₀)) :
    (ν.prod η).map (fun z : G₁ × G ↦ z.1 * complementInclusion z.2) = μ := by
  have hc : Continuous (fun z : G₁ × G ↦ z.1 * complementInclusion z.2) :=
    continuous_fst.mul (continuous_complementInclusion.comp continuous_snd)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable]
  have hi : Integrable (fun z : G₁ × G ↦ f (z.1 * complementInclusion z.2)) (ν.prod η) :=
    (f.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  exact recursive_unitary_haar μ ν η hcol f f.continuous

end QECC.Construction
