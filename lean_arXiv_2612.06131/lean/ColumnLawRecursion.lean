module
public import ColumnLawProbability
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

def prepend {n : ℕ} (p : ℂ × (Fin n → ℂ)) : Fin (n+1) → ℂ := Fin.cons p.1 p.2
def singleton (z : ℂ) (_ : Fin 1) := z
def scale {n : ℕ} (p : ℝ × (Fin n → ℂ)) (i : Fin n) : ℂ := (√p.1 : ℂ) * p.2 i
def onePhase (θ : ℝ) : Fin 1 → ℂ := singleton (cis θ)
def nextColumn {n : ℕ} (p : ℝ × ℝ × (Fin n → ℂ)) : Fin (n+1) → ℂ :=
  prepend (fromRadiusPhase (p.1,p.2.1), scale (1-p.1,p.2.2))

@[fun_prop] theorem measurable_cis : Measurable cis := by unfold cis; fun_prop
@[fun_prop] theorem measurable_fromRadiusPhase : Measurable fromRadiusPhase := by unfold fromRadiusPhase; fun_prop
@[fun_prop] theorem measurable_singleton : Measurable singleton := measurable_pi_iff.mpr fun _ ↦ measurable_id
@[fun_prop] theorem measurable_prepend {n : ℕ} : Measurable (@prepend n) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [prepend] using (measurable_fst : Measurable (Prod.fst : ℂ × (Fin n → ℂ) → ℂ))
  · simpa [prepend, Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : ℂ × (Fin n → ℂ) → _))
@[fun_prop] theorem measurable_scale {n : ℕ} : Measurable (@scale n) := by unfold scale; fun_prop
@[fun_prop] theorem measurable_onePhase : Measurable onePhase := measurable_singleton.comp measurable_cis
@[fun_prop] theorem measurable_nextColumn {n : ℕ} : Measurable (@nextColumn n) := by
  unfold nextColumn; fun_prop

/-- Continuous stick-breaking law. Start in one coordinate with a uniform
phase. Each new coordinate takes a fresh beta fraction of the squared norm
and an independent phase; the old vector is scaled by the remaining radius. -/
def column : (n : ℕ) → Measure (Fin (n+1) → ℂ)
  | 0 => phase.map onePhase
  | n+1 => ((betaFraction n).prod (phase.prod (column n))).map nextColumn

instance columnProbability (n : ℕ) : IsProbabilityMeasure (column n) := by
  induction n with
  | zero => exact (Measure.isProbabilityMeasure_map_iff measurable_onePhase.aemeasurable).mpr inferInstance
  | succ n ih =>
    letI : IsProbabilityMeasure (column n) := ih
    exact (Measure.isProbabilityMeasure_map_iff measurable_nextColumn.aemeasurable).mpr inferInstance

private theorem shuffle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have mid := (measurePreserving_prodAssoc c b d).comp
    (((measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)).comp
      ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp
    (((MeasurePreserving.id a).prod mid).comp (measurePreserving_prodAssoc a b (c.prod d)))

private theorem factor {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {a : Measure A} {b : Measure B} {c : Measure C} {f : A → B} {g : A → C} {k : B → C}
    (hf : MeasurePreserving f a b) (hg : MeasurePreserving g a c) (hk : Measurable k)
    (comm : ∀ x, k (f x) = g x) : MeasurePreserving k b c := by
  refine ⟨hk,?_⟩
  rw [← hf.map_eq, Measure.map_map hk hf.measurable]
  simpa only [show k ∘ f = g from funext comm] using hg.map_eq

private def splitPositive (p : ℝ × ℝ) : ℝ × ℝ := split (max p.1 0,p.2)
private theorem positive_split (n : ℕ) : MeasurePreserving splitPositive
    ((gammaRadius (n+1)).prod (betaFraction n)) ((gammaRadius 0).prod (gammaRadius n)) := by
  have h : MeasurePreserving split ((gammaRadius (n+1)).prod (betaFraction n))
      ((gammaRadius 0).prod (gammaRadius n)) := ⟨by unfold split; fun_prop, beta_gamma_split n⟩
  apply h.congr (by unfold splitPositive split; fun_prop)
  have ht : ∀ᵐ t ∂gammaRadius (n+1), 0 < t := by
    apply withDensity_absolutelyContinuous _ _ |>.ae_le
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [quasiMeasurePreserving_fst.ae ht] with p hp
  simp [splitPositive, max_eq_left hp.le]

private theorem prepend_iid (n : ℕ) : MeasurePreserving (@prepend n)
    (gauss.prod (Measure.pi fun _ : Fin n ↦ gauss)) (Measure.pi fun _ : Fin (n+1) ↦ gauss) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ gauss) 0).symm _
  apply h.congr measurable_prepend
  filter_upwards [] with p
  exact Fin.insertNth_zero' p.1 p.2

private theorem singleton_iid : MeasurePreserving singleton gauss (Measure.pi fun _ : Fin 1 ↦ gauss) := by
  exact (measurePreserving_piUnique (fun _ : Fin 1 ↦ gauss)).symm _

/-- Independent gamma radius and stick-breaking direction reconstruct a vector
of independent standard complex Gaussians in every positive dimension. -/
theorem reconstruct_gaussian (n : ℕ) : MeasurePreserving (@scale (n+1))
    ((gammaRadius n).prod (column n)) (Measure.pi fun _ : Fin (n+1) ↦ gauss) := by
  have polar : MeasurePreserving fromRadiusPhase ((gammaRadius 0).prod phase) gauss :=
    ⟨measurable_fromRadiusPhase,gaussian_radius_phase⟩
  induction n with
  | zero =>
    exact factor ((MeasurePreserving.id (gammaRadius 0)).prod (measurable_onePhase.measurePreserving phase))
      (singleton_iid.comp polar) measurable_scale (fun _ ↦ rfl)
  | succ n IH =>
    let μ := phase.prod (column n)
    let γ := gammaRadius (n+1)
    let β := betaFraction n
    have initial := (MeasurePreserving.id γ).prod (measurable_nextColumn.measurePreserving (β.prod μ))
    have pair := ((positive_split n).prod (MeasurePreserving.id μ)).comp
      ((measurePreserving_prodAssoc γ β μ).symm _)
    have grouped := (shuffle (gammaRadius 0) (gammaRadius n) phase (column n)).comp pair
    have final := (prepend_iid (n+1)).comp ((polar.prod IH).comp grouped)
    apply factor initial final measurable_scale
    rintro ⟨t,z,θ,u⟩
    change scale (t,nextColumn (z,θ,u)) = prepend
      (fromRadiusPhase ((splitPositive (t,z)).1,θ),scale ((splitPositive (t,z)).2,u))
    have mulsqrt (x : ℝ) : √(max t 0*x) = √t * √x := by
      rw [Real.sqrt_mul (le_max_right t 0)]
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
      · simp [max_eq_right (le_of_not_ge ht), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht)]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      simp only [nextColumn, prepend, scale, fromRadiusPhase, splitPositive, split, Fin.cons_zero,
        Fin.cons_succ, mulsqrt,Complex.ofReal_mul,mul_assoc]

end QECC.ColumnLaw
