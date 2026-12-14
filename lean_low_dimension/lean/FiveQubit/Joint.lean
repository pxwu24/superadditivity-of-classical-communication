import FiveQubit.Graph
import FiveQubit.Pair
import FiveQubit.Covariance

/-!
# The two-copy witness
Combining the exact displacement calculation with the isometric
implementation and the partial trace. No entropy estimates on one
use of the channel enter this result.
-/
noncomputable section
namespace FiveQubit.Joint
open FiveQubit.Geometry FiveQubit.Readout FiveQubit.Graph
open scoped Kronecker

theorem word_graph (w : K) : (Gates.word w).mat =
    (625:ℂ)⁻¹ • ∑ u : K, ∑ z : K, graphTerm w u z :=
  graph_expansion w

theorem pair_output (i j : Flag) (w : K) :
    (Gates.pair (Gates.word w) (i,j)).mat = selected i j w := by
  have hv : ∀ (u z v z' : K),
      Gates.branch (i,j) (V u z ⊗ₖ V v z') =
      if z = mul (flag i) u ∧ z' = mul (flag j) v then (25 : ℂ) • W u v else 0 :=
    Gates.output_V i j
  change Gates.branch (i,j) (Gates.word w).mat = _
  rw [word_graph, Gates.branch_smul, Gates.branch_sum]
  simp_rw [Gates.branch_sum, graphTerm, Gates.branch_smul, hv]
  exact graph_reduction i j w

theorem pair_square (i j : Flag) (w : K) :
    (5 : ℝ) • ((Gates.pair (Gates.word w) (i,j)).mat *
      (Gates.pair (Gates.word w) (i,j)).mat) =
      (Gates.pair (Gates.word w) (i,j)).mat := by
  rw [pair_output, selected_square]

theorem pair_sum (i j : Flag) :
    ∑ w, (Gates.pair (Gates.word w) (i,j)).mat = 1 := by
  simp_rw [pair_output]
  exact selected_sum _ _

theorem pair_entropy (i j : Flag) (w : K) :
    (Gates.pair (Gates.word w) (i,j)).entropy = Real.log 5 :=
  State.entropy_of_scaled_projection _ _ (by norm_num) (pair_square i j w)


private def step : F ≃ F where
  toFun a := 1+a
  invFun a := a-1
  left_inv a := by ring
  right_inv a := by ring

/-- The support of the conditional state lies in the eigenspace labelled
by the transmitted linear combination. -/
theorem read_eigen (u v w : K) :
    W u v * rho u v w = ZMod.stdAddChar (Geometry.read u w) • rho u v w := by
  have he : term u v w 1 * rho u v w = rho u v w := by
    change term u v w 1 * ((25:ℂ)⁻¹ • ∑ b, term u v w b) =
      (25:ℂ)⁻¹ • ∑ b, term u v w b
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [term_add]
    exact congrArg (fun A : Matrix K K ℂ => (25:ℂ)⁻¹ • A)
      (Equiv.sum_comp step (term u v w))
  have hs (x : K) : scale 1 x = x := by simp [scale]
  unfold term at he
  rw [hs, hs, neg_mul, one_mul, smul_mul_assoc] at he
  have h := congrArg (fun M : Matrix K K ℂ => ZMod.stdAddChar (Geometry.read u w) • M) he
  change ZMod.stdAddChar (Geometry.read u w) • (ZMod.stdAddChar (-(Geometry.read u w)) •
    (W u v * rho u v w)) = ZMod.stdAddChar (Geometry.read u w) • rho u v w at h
  rw [smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul] at h
  exact h

/-- Conditional state form of deterministic Weyl readout, for all 900 cases. -/
theorem pair_readout (i j : Flag) (w : K) :
    W (key i j) (partner i j) * (Gates.pair (Gates.word w) (i,j)).mat =
      ZMod.stdAddChar (Geometry.read (key i j) w) •
        (Gates.pair (Gates.word w) (i,j)).mat := by
  rw [pair_output]
  exact read_eigen _ _ _

#print axioms pair_output
#print axioms pair_entropy
#print axioms pair_sum
#print axioms pair_readout
end FiveQubit.Joint

