import FiveQubit.Readout
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Expansion and reduction of the graph-state ensemble
The computation uses all four coordinates of the input ket. The Fourier
sum over the graph is proved by evaluating each matrix entry, where
exactly one translation survives. The sum over surviving Weyls is
subsequently reindexed along the line of Eq. (19).
-/

noncomputable section
namespace FiveQubit.Graph
open FiveQubit.Geometry FiveQubit.Readout Finset ZMod AddChar
open scoped Kronecker

abbrev JointPos := K × K

def phaseAt (w : K) (x : JointPos) := phase w x.1.1 x.1.2 x.2.1 x.2.2
def offset (x y : JointPos) : K × K :=
  ((y.1.1 - x.1.1, y.2.2 - x.2.2), (y.1.2 - x.1.2, y.2.1 - x.2.1))

def graphTerm (w u z : K) : Matrix JointPos JointPos ℂ :=
  stdAddChar (-(Geometry.read u w)) • (V u z ⊗ₖ V (first z) (second u))

private theorem offset_iff (x y : JointPos) (u z : K) :
    (u,z) = offset x y ↔
      y.1 = (x.1.1+u.1,x.1.2+z.1) ∧
      y.2 = (x.2.1+(first z).1,x.2.2+(second u).1) := by
  obtain ⟨hf,hs⟩ := graph_components u z
  rw [hf,hs]
  simp only [offset, Prod.ext_iff, eq_sub_iff_add_eq]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁.symm.trans (add_comm _ _), h₃.symm.trans (add_comm _ _)⟩,
      h₄.symm.trans (add_comm _ _), h₂.symm.trans (add_comm _ _)⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨(add_comm _ _).trans h₁.symm, (add_comm _ _).trans h₄.symm⟩,
      (add_comm _ _).trans h₂.symm, (add_comm _ _).trans h₃.symm⟩

theorem graph_entry (w u z : K) (y x : JointPos) :
    graphTerm w u z y x = if (u,z) = offset x y then
      stdAddChar (phaseAt w y - phaseAt w x) else 0 := by
  simp only [graphTerm, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    V, Matrix.of_apply]
  by_cases he : y.1 = (x.1.1+u.1,x.1.2+z.1)
  · by_cases he' : y.2 = (x.2.1+(first z).1,x.2.2+(second u).1)
    · rw [ite_eq_left he, ite_eq_left he', ite_eq_left ((offset_iff x y u z).mpr ⟨he,he'⟩)]
      rw [← map_add_eq_mul, ← map_add_eq_mul]
      congr 1
      have h := graph_eigenphase u z w x.1.1 x.1.2 x.2.1 x.2.2
      unfold graphWeyl at h
      unfold phaseAt
      rw [he, he']
      dsimp only
      apply eq_sub_iff_add_eq.mpr
      rw [eq_sub_iff_add_eq.mpr h.symm]
      ring
    · simp [offset_iff,he,he']
  · simp [offset_iff,he]

def ketMatrix (w : K) : Matrix JointPos JointPos ℂ := Matrix.of fun y x =>
  ((25:ℂ)⁻¹ * stdAddChar (phaseAt w y)) * star ((25:ℂ)⁻¹ * stdAddChar (phaseAt w x))

private theorem word_entry (w : K) (y x : JointPos) :
    ketMatrix w y x = (625:ℂ)⁻¹ * stdAddChar (phaseAt w y - phaseAt w x) := by
  change ((25:ℂ)⁻¹ * stdAddChar (phaseAt w y)) *
    star ((25:ℂ)⁻¹ * stdAddChar (phaseAt w x)) = _
  rw [star_mul, Gates.star_phase, sub_eq_add_neg, map_add_eq_mul]
  simp only [Complex.star_def, map_inv₀, map_ofNat]
  ring

theorem graph_expansion (w : K) :
    ketMatrix w = (625:ℂ)⁻¹ • ∑ u : K, ∑ z : K, graphTerm w u z := by
  ext y x
  rw [word_entry, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, graph_entry]
  let f : K × K → ℂ := fun p => if p = offset x y then stdAddChar (phaseAt w y - phaseAt w x) else 0
  have h : ∑ p, f p = stdAddChar (phaseAt w y - phaseAt w x) := by
    simp [f]
  rw [Fintype.sum_prod_type] at h
  exact congrArg (fun a => (625:ℂ)⁻¹ * a) h.symm

/-- Reindex without a choice principle by the five scalar multiples of the selected label. -/
theorem sum_line (i j : Flag) (f : K → Matrix K K ℂ) :
    (∑ u, if line i j u then f u else 0) = ∑ a, f (scale a (key i j)) := by
  rw [← sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => scale a (key i j)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨mem_univ _, (line_iff_scale i j _).mpr ⟨a,rfl⟩⟩
  · intro a _ b _ hab
    have h : ∀ (d : Direction) (a b : F), scale a (gen d) = scale b (gen d) → a=b := by
      decide +kernel
    exact h (dir i j) a b hab
  · intro u hu
    obtain ⟨a,h⟩ := (line_iff_scale i j u).mp (Finset.mem_filter.mp hu).2
    exact ⟨a,mem_univ _,h.symm⟩
  · intro a _
    rfl

def survivor (i j : Flag) (w u z : K) : Matrix K K ℂ :=
  stdAddChar (-(Geometry.read u w)) •
    (if z = mul (flag i) u ∧ second u = mul (flag j) (first z) then
      (25:ℂ) • W u (first z) else 0)

def survivingTerm (i : Flag) (w u : K) : Matrix K K ℂ :=
  stdAddChar (-(Geometry.read u w)) • ((25:ℂ) • W u (first (mul (flag i) u)))

theorem first_filter (i j : Flag) (w u : K) :
    ∑ z, survivor i j w u z = if line i j u then survivingTerm i w u else 0 := by
  simp only [survivor, ite_and, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
  rfl

theorem surviving_scale (i j : Flag) (w : K) (a : F) :
    survivingTerm i w (scale a (key i j)) =
      (25:ℂ) • term (key i j) (partner i j) w a := by
  have hs : ∀ i j a, first (mul (flag i) (scale a (key i j))) = scale a (partner i j) := by
    decide +kernel
  unfold survivingTerm term
  rw [hs, scaled_read, neg_mul, smul_comm]

theorem graph_reduction (i j : Flag) (w : K) :
    (625:ℂ)⁻¹ • (∑ u, ∑ z, survivor i j w u z) = selected i j w := by
  simp_rw [first_filter]
  rw [sum_line]
  simp_rw [surviving_scale]
  rw [← smul_sum, smul_smul, show (625:ℂ)⁻¹ * 25 = (25:ℂ)⁻¹ by norm_num]
  rfl

#print axioms graph_expansion
#print axioms graph_reduction
end FiveQubit.Graph

