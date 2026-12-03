module
public import MeanGaussian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.HasLaw
@[expose] public section
namespace QECMean
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped Matrix InnerProductSpace BoundedContinuousFunction
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "V" => EuclideanSpace ℂ I
local notation "G" => unitary (Matrix I I ℂ)

def matrixAction : G ≃* (V ≃ₗᵢ[ℂ] V) :=
  (Unitary.mapEquiv (.ofClass (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ)))).toMulEquiv.trans
    Unitary.linearIsometryEquiv

theorem matrixAction_apply (U : G) (x : V) : matrixAction U x = Matrix.toEuclideanCLM (𝕜:=ℂ) (U:Matrix I I ℂ) x := rfl

theorem matrixAction_coordinates (U : G) (x : V) : ofLp (matrixAction U x) = (U:Matrix I I ℂ) *ᵥ ofLp x := rfl

theorem continuous_action : Continuous (fun p : G × V ↦ matrixAction p.1 p.2) := by
  change Continuous (fun p : G×V ↦ toLp 2 ((p.1 : Matrix I I ℂ) *ᵥ p.2.ofLp))
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℂ)).comp
  have hM : Continuous (fun p : G×V ↦ (p.1 : Matrix I I ℂ)) := continuous_subtype_val.comp continuous_fst
  have hV : Continuous (fun p : G×V ↦ p.2.ofLp) := (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℂ)).comp continuous_snd
  exact hM.matrix_mulVec hV

theorem continuous_matrixAct {T : Type*} [TopologicalSpace T] (g : T → G) (v : T → V)
    (hg : Continuous g) (hv : Continuous v) : Continuous (fun t ↦ matrixAction (g t) (v t)) := by
  have h := (continuous_action (I:=I)).comp (f:=fun t : T ↦ (g t,v t)) (hg.prodMk hv)
  simpa only [Function.comp_def] using h

private theorem base_with_first (i : I) (x : V) (hx : ‖x‖=1) :
    ∃ B : OrthonormalBasis I ℂ V, B i=x := by
  let v (_ : I) := x
  have h : Orthonormal ℂ (({i} : Set I).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro j k
    have hj : j=k := Subsingleton.elim _ _
    subst k; simp [v, inner_self_eq_norm_sq_to_K, hx]
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨B,hB i (mem_singleton i)⟩

theorem unitary_transitive (x y : V) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ∃ u : G, matrixAction u x = y := by
  let i := Classical.arbitrary I
  obtain ⟨B,hB⟩ := base_with_first i x hx
  obtain ⟨C,hC⟩ := base_with_first i y hy
  let t := B.repr.trans C.repr.symm
  refine ⟨matrixAction.symm t, ?_⟩
  rw [MulEquiv.apply_symm_apply]
  change C.repr.symm (B.repr x) = y
  rw [← hB, B.repr_self, ← C.repr_self i, LinearIsometryEquiv.symm_apply_apply, hC]

/-- Giving an independent Haar-rotated fixed unit vector the radius of an
independent Gaussian produces the Gaussian law. The proof averages over
the actual unitary group and does not assume uniformity of the direction. -/
theorem polar_gaussian_law [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (x : V) (hx : ‖x‖=1) :
    HasLaw (fun p : V × G ↦ ‖p.1‖ • matrixAction p.2 x) (standardLaw I)
      ((standardLaw I).prod μ) := by
  let γ := standardLaw I
  have hcx' := continuous_matrixAct (fun p : V×G ↦ p.2) (fun _ ↦ x) continuous_snd continuous_const
  have hc : Continuous (fun p : V × G ↦ ‖p.1‖ • matrixAction p.2 x) :=
    (continuous_fst.norm : Continuous (fun p : V×G ↦ ‖p.1‖)).smul hcx'
  refine ⟨hc.aemeasurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have integr (F : V × G → V) (hF : Continuous F) : Integrable (fun p ↦ f (F p)) (γ.prod μ) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp hF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
  have equiv (z : V) : ∃ u : G, z=‖z‖ • matrixAction u x := by
    by_cases hz : z=0
    · exact ⟨1, by simp [hz]⟩
    obtain ⟨u,h⟩ := unitary_transitive x (‖z‖⁻¹ • z) hx (by simp [norm_smul, hz])
    exact ⟨u, by rw [h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]⟩
  have orbits (z : V) : (∫ u, f (‖z‖ • matrixAction u x) ∂μ) = ∫ u, f (matrixAction u z) ∂μ := by
    obtain ⟨a,ha⟩ := equiv z
    have he (u : G) : matrixAction u z = ‖z‖ • matrixAction (u*a) x := by
      conv_lhs => arg 2; rw [ha]
      rw [map_mul]
      exact (matrixAction u).toLinearMap.map_smul_of_tower _ _
    simp_rw [he]
    exact (integral_mul_right_eq_self (fun u : G ↦ f (‖z‖ • matrixAction u x)) a).symm
  rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable, integral_prod _ (integr _ hc)]
  simp_rw [orbits]
  rw [integral_integral_swap (f:=fun z u ↦ f (matrixAction u z)) (integr _ (continuous_matrixAct (fun p : V×G ↦ p.2)
    (fun p ↦ p.1) continuous_snd continuous_fst))]
  calc _ = ∫ _ : G, (∫ z, f z ∂γ) ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun u ↦ rotation_integral I (matrixAction u) (fun z ↦ f z))
       _ = _ := by simp [γ]

#print axioms polar_gaussian_law
end
end QECMean
