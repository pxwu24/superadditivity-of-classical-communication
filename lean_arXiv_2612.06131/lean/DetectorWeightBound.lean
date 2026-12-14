import DetectorOperator

open Matrix Finset Set Metric MeasureTheory WithLp
open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QECDetector
variable {α κ D : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Fintype D] [DecidableEq D]
variable [Nonempty D]

def innerMoment (Q : α → κ → unitary (Matrix D D ℂ)) (w : sphere (0:WeightSpace κ) 1) : ℝ :=
  ∫ x : sphere (0:EuclideanSpace ℂ D) 1,
    testPoly (Fintype.card D) (rayleigh (testMatrix Q w.val) x.val) ∂sphereLaw (EuclideanSpace ℂ D)

theorem continuous_testPoly (m : ℕ) : Continuous (testPoly m) := by
  unfold testPoly QECBudget.evenSum
  fun_prop

theorem innerMoment_integrable [Nontrivial (WeightSpace κ)] (Q : α → κ → unitary (Matrix D D ℂ)) :
    Integrable (innerMoment Q) (sphereLaw (WeightSpace κ)) := by
  let μ := sphereLaw (WeightSpace κ)
  let ν := sphereLaw (EuclideanSpace ℂ D)
  let F := fun z : sphere (0:WeightSpace κ) 1 × sphere (0:EuclideanSpace ℂ D) 1 =>
    testPoly (Fintype.card D) (rayleigh (testMap Q z.1.val) z.2.val)
  have hc : Continuous F := by
    dsimp [F]
    apply (continuous_testPoly _).comp
    unfold rayleigh
    fun_prop
  have hi : Integrable F (μ.prod ν) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.integral_prod_left

private theorem op_cap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    ∃ u : sphere (0:E) 1, ∀ v : sphere (0:E) 1,
      v ∈ ball u (1/500) → 0.998 * ‖T‖ ≤ ‖T v.val‖ := by
  haveI : Nonempty (sphere (0:E) 1) := (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0:ℝ) ≤ 1)).coe_sort
  have ne : (univ : Set (sphere (0:E) 1)).Nonempty := Set.univ_nonempty
  obtain ⟨u,_,hmax⟩ := isCompact_univ.exists_isMaxOn ne (T.continuous.comp continuous_subtype_val).norm.continuousOn
  have hb : ‖T‖ ≤ ‖T u.val‖ := by
    apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    by_cases hx : x=0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    let v : sphere (0:E) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hn.ne']⟩
    have hh := hmax (Set.mem_univ v)
    change ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T u.val‖ at hh
    rw [T.map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hn).mp hh
  refine ⟨u,fun v hv => ?_⟩
  have hs := T.le_opNorm (u.val - v.val)
  have hn : ‖u.val - v.val‖ ≤ 1/500 := by
    rw [←dist_eq_norm,dist_comm]
    exact le_of_lt hv
  have ht := (norm_sub_norm_le (T u.val) (T v.val)).trans (by
    simpa only [map_sub] using hs.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg T)))
  linarith

/-- The W sphere in the published objective detects any violation, as soon
as the stated local x-moment bound has been proved for Hermitian matrices. -/
theorem detector_from_inner [Nontrivial (WeightSpace κ)] (Q : α → κ → unitary (Matrix D D ℂ))
    (mpos : 0 < Fintype.card D)
    (inner_bound : ∀ (C : ℝ) (w : sphere (0:WeightSpace κ) 1),
      0.433 < C → 0.998*C ≤ ‖testMatrix Q w.val‖ → ‖testMatrix Q w.val‖ ≤ C →
      ‖(testMatrix Q w.val).trace‖ < (Fintype.card D:ℝ)/1000 →
      testPoly (Fintype.card D) 0.287 / (3:ℝ)^(Fintype.card D-1) ≤ innerMoment Q w)
    (hh : objective Q < 1) :
    sSup (Set.range (fun w : {W : Matrix κ κ ℂ // QECVerification.admissible W} =>
      ‖QECReal.weighted (QECReal.relativeAverage Q) w.val‖)) ≤ 0.433 := by
  let T := testMap Q
  have hu (w : sphere (0:WeightSpace κ) 1) : ‖testMatrix Q w.val‖ ≤ ‖T‖ := by
    change ‖T w.val‖ ≤ _
    simpa using T.le_opNorm w.val
  have op_le : ‖T‖ ≤ 0.433 := by
    by_contra! high
    obtain ⟨u,cap⟩ := op_cap T
    let μ := sphereLaw (WeightSpace κ)
    let m := Fintype.card D
    let k := Fintype.card κ
    let b := testPoly m 0.287 / (3:ℝ)^(m-1)
    have he := objective_trace_lt_one Q hh
    have hm : 0 < (m:ℝ) := by exact_mod_cast mpos
    have ht (w : sphere (0:WeightSpace κ) 1) : ‖(testMatrix Q w.val).trace‖ < (m:ℝ)/1000 := by
      have z := traceEnergy_controls Q w
      change 10^6/(m:ℝ)^2 * traceEnergy Q < 1 at he
      have a : traceEnergy Q * 10^6 < (m:ℝ)^2 := by
        rw [div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hm)] at he
        linarith
      apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      nlinarith
    have hcap : (1/(1001:ℝ))^(k^2) ≤ μ.real (ball u (1/500)) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (weight_dimension (κ := κ))).trans (sphere_cap _ u)
    have hb := QECC.Construction.mean_lower_on_event μ (innerMoment Q) (ball u (1/500)) measurableSet_ball
      (innerMoment_integrable Q) (fun w => integral_nonneg fun x => (testPoly_pos _ _).le) b
      (fun w h => inner_bound _ w high (cap w h) (hu w) (ht w))
    have item := (mul_le_mul_of_nonneg_right hcap (show 0 ≤ b from div_nonneg (testPoly_pos _ _).le (by positivity))).trans hb
    change (1/(1001:ℝ))^(k^2) * (testPoly m 0.287 / 3^(m-1)) ≤ angularMoment Q at item
    have hp := testPoly_pos m 0.287
    have hden : 0 < ((1001:ℝ)^(k^2) * 3^(m-1)) := by positivity
    rw [one_div, inv_pow, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)] at item
    have hfirst : 1 ≤ 1000*(3:ℝ)^(m-1)*1001^(k^2) / testPoly m 0.287 * angularMoment Q := by
      rw [div_mul_eq_mul_div, one_le_div hp]
      nlinarith [angularMoment_nonneg Q]
    have hsecond : 0 ≤ 10^6/(m:ℝ)^2 * traceEnergy Q := mul_nonneg (by positivity) (traceEnergy_nonneg Q)
    exact (not_lt_of_ge (le_add_of_le_of_nonneg hfirst hsecond)) hh
  apply Real.sSup_le _ (by norm_num)
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := sphere_surjective w.property
  change ‖QECReal.weighted (QECReal.relativeAverage Q) w.val‖ ≤ _
  rw [←hv]
  exact (hu v).trans op_le

end QECDetector
