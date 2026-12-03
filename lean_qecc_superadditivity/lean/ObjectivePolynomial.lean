import EntryEvaluation
import DetectorOperator
import Mathlib.Topology.ContinuousMap.Algebra

/-! A single complex polynomial in the unitary entries and their conjugates
represents the actual objective (16). Its coefficients are integrated on
the two spheres, and are independent of the chosen array. -/
namespace QECC.Construction
open Matrix MvPolynomial Finset QECDetector MeasureTheory Metric
open scoped Matrix BigOperators InnerProductSpace
noncomputable section
variable {A I D : Type*} [Fintype A] [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
  [Nonempty D] [Nontrivial (WeightSpace I)]
abbrev Angles (I D : Type*) [Fintype I] [Fintype D] :=
  sphere (0 : WeightSpace I) 1 × sphere (0 : EuclideanSpace ℂ D) 1

private theorem eval₂_haar {V : Type*} [CommSemiring V] [Nontrivial V]
    (ev : V →+* ℂ) (w : V) (m : ℕ) (a : ℕ → V) (b : I → I → D → D → V)
    (values : EntryVar A I D → ℂ) :
    (haarTest (A := A) m w a b).eval₂ ev values =
      eval values (haarTest m (ev w) (fun j => ev (a j)) (fun i j u v => ev (b i j u v))) := by
  rw [MvPolynomial.eval₂_eq_eval_map]
  simp [haarTest, rayleighEntries, compressedEntry]

private theorem real_rayleigh (Q : A → I → unitary (Matrix D D ℂ)) (w : WeightSpace I)
    (x : EuclideanSpace ℂ D) :
    star (WithLp.ofLp x) ⬝ᵥ (testMatrix Q w *ᵥ WithLp.ofLp x) = (rayleigh (testMatrix Q w) x : ℂ) := by
  let z := star (WithLp.ofLp x) ⬝ᵥ (testMatrix Q w *ᵥ WithLp.ofLp x)
  have hz : star z = z := (testMatrix_hermitian Q w).star_dotProduct_mulVec_comm _ _
  have hreal : z.im = 0 := by
    have h := congrArg Complex.im hz
    change -z.im = z.im at h
    linarith
  have hre : rayleigh (testMatrix Q w) x = z.re := by
    rw [rayleigh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hre]
  exact Complex.ext rfl (by simpa using hreal)

local notation "Ω" => (sphere (0 : WeightSpace I) 1 × sphere (0 : EuclideanSpace ℂ D) 1)

set_option maxHeartbeats 500000 in
theorem actual_objective_polynomial :
    ∃ p : MvPolynomial (EntryVar A I D) ℂ, p.totalDegree ≤ 64 * Fintype.card D ∧
      ∀ Q : A → I → unitary (Matrix D D ℂ), eval (entries Q) p = (objective Q : ℂ) := by
  letI : Nonempty (sphere (0 : WeightSpace I) 1) := (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0:ℝ) ≤ 1)).coe_sort
  letI : Nonempty (sphere (0 : EuclideanSpace ℂ D) 1) := (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0:ℝ) ≤ 1)).coe_sort
  let μ := (sphereLaw (WeightSpace I)).prod (sphereLaw (EuclideanSpace ℂ D))
  let m := Fintype.card D
  let scale : ℝ := 1000 * 3^(m-1) * 1001^(Fintype.card I ^ 2) / testPoly m 0.287
  let pen : ℝ := 10^6 / (m : ℝ)^2
  let w : C(Ω,ℂ) := ContinuousMap.const _ ((Fintype.card A : ℂ)⁻¹)
  let a : ℕ → C(Ω,ℂ) := fun j => ContinuousMap.const _ (((theta m : ℝ) : ℂ)^(2*j)/(2*j).factorial)
  let b (i j : I) (u v : D) : C(Ω,ℂ) :=
    ⟨fun z => matrixOf z.1.val i j * star (z.2.val u) * z.2.val v, by
      unfold matrixOf
      fun_prop⟩
  let rawP := haarTest (A := A) m w a b
  let lift : C(Ω,ℂ) →+* (Ω → ℂ) := ContinuousMap.coeFnRingHom
  let poly := MvPolynomial.map lift rawP
  let T : MvPolynomial (EntryVar A I D) ℂ := tracePenalty ((Fintype.card A : ℂ)⁻¹) (fun i j => if i=j then 0 else 1)
  refine ⟨C (scale : ℂ) * integrateCoefficients μ poly + C (pen : ℂ) * T, ?_, ?_⟩
  · apply (totalDegree_add ..).trans
    apply max_le
    · apply (totalDegree_mul ..).trans
      have he : poly = haarTest (A := A) m (lift w) (fun j => lift (a j))
          (fun i j u v => lift (b i j u v)) := by
        simp [poly,rawP,haarTest,rayleighEntries,compressedEntry]
      simpa using (integrated_degree μ poly).trans (he.symm ▸ haar_test_degree (A := A) m
        (lift w) (fun j => lift (a j)) (fun i j u v => lift (b i j u v)))
    · apply (totalDegree_mul ..).trans
      have hm : 0 < m := Fintype.card_pos
      simpa [T] using (trace_penalty_degree (A:=A) (D:=D) ((Fintype.card A : ℂ)⁻¹)
        (fun i j : I => if i=j then 0 else 1)).trans (by omega : 4 ≤ 64*m)
  · intro Q
    have integ (d) : Integrable (poly.coeff d) μ := by
      rw [show poly.coeff d = lift (rawP.coeff d) from MvPolynomial.coeff_map ..]
      exact (rawP.coeff d).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have val (z : Ω) : poly.eval₂ (Pi.evalRingHom _ z) (entries Q) =
        (testPoly m (rayleigh (testMatrix Q z.1.val) z.2.val) : ℂ) := by
      change (MvPolynomial.map lift rawP).eval₂ _ _ = _
      rw [MvPolynomial.eval₂_map]
      rw [eval₂_haar]
      exact eval_test Q (matrixOf z.1.val) (WithLp.ofLp z.2.val) m _ _
        (real_rayleigh Q z.1.val z.2.val)
    have co : Continuous (fun z : Ω =>
        (testPoly m (rayleigh (testMatrix Q z.1.val) z.2.val) : ℂ)) := by
      change Continuous (fun z : Ω => ((testPoly m (rayleigh (testMap Q z.1.val) z.2.val) : ℝ) : ℂ))
      unfold testPoly QECBudget.evenSum rayleigh
      fun_prop
    simp only [map_add, map_mul, eval_C, integral_evaluation μ poly (entries Q) (fun d _ => integ d),
      T, eval_trace_penalty]
    have iv : (∫ z : Ω, poly.eval₂ (Pi.evalRingHom _ z) (entries Q) ∂μ) =
        ∫ z : Ω, (testPoly m (rayleigh (testMatrix Q z.1.val) z.2.val) : ℂ) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall val)
    rw [iv]
    dsimp only [μ]
    rw [integral_prod _ (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [integral_complex_ofReal]
    simp [objective, angularMoment, traceEnergy, scale, pen, m]

#print axioms actual_objective_polynomial
end
end QECC.Construction
