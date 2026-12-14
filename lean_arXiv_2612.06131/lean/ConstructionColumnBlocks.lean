module
public import ConstructionHaarExtension
public import Mathlib.Data.Matrix.Block

public section
namespace QECC.Construction
open Matrix
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "D" => Matrix d d ℂ
local notation "M" => Matrix (Unit ⊕ d) (Unit ⊕ d) ℂ
local notation "e₀" => (Pi.single (Sum.inl () : Unit ⊕ d) (1:ℂ) : Unit ⊕ d → ℂ)

/-- The first-column stabilizer is exactly the set of block unitaries
1 ⊕ V on the orthogonal complement, as used by the recursive construction. -/
theorem column_stabilizer_blocks (W : unitary M) (hW : (W:M) *ᵥ e₀ = e₀) :
    ∃ V : unitary D, (W:M) = fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (V:D) := by
  let B := (W:M).toBlocks₂₂
  have hi : ((W⁻¹:unitary M):M) *ᵥ e₀ = e₀ :=
    (columnStabilizer e₀).inv_mem hW
  rw [mulVec_single_one] at hW hi
  have first (i : Unit ⊕ d) : (W:M) i (.inl ()) = e₀ i := congrFun hW i
  have firstAdj (i : Unit ⊕ d) : star ((W:M) (.inl ()) i) = e₀ i := congrFun hi i
  have hblock : (W:M) = fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 B := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simpa using first (.inl ())
    · have h := firstAdj (.inr j)
      simpa using h
    · simpa using first (.inr i)
    · rfl
  have hb₁ := Unitary.coe_star_mul_self W
  have hb₂ := Unitary.coe_mul_star_self W
  change (W:M)ᴴ * (W:M) = 1 at hb₁
  change (W:M) * (W:M)ᴴ = 1 at hb₂
  rw [hblock, fromBlocks_conjTranspose, fromBlocks_multiply] at hb₁ hb₂
  have bot_one : Matrix.toBlocks₂₂ (1 : M) = (1 : D) := by
    rw [← fromBlocks_one (l := Unit) (m := d)]
    rfl
  have hu : B ∈ unitary D := by
    constructor
    · change Bᴴ * B = 1
      simpa [bot_one] using congrArg Matrix.toBlocks₂₂ hb₁
    · change B * Bᴴ = 1
      simpa [bot_one] using congrArg Matrix.toBlocks₂₂ hb₂
  exact ⟨⟨B,hu⟩, hblock⟩

theorem equal_first_column_block_factor (S T : unitary M)
    (h : (S:M) *ᵥ e₀ = (T:M) *ᵥ e₀) :
    ∃ V : unitary D, (T:M) = (S:M) * fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (V:D) := by
  obtain ⟨K, hK⟩ := column_fibres_are_cosets e₀ S T h
  obtain ⟨V,hV⟩ := column_stabilizer_blocks K.val K.property
  exact ⟨V, by rw [hK, Submonoid.coe_mul, hV]⟩

end QECC.Construction
