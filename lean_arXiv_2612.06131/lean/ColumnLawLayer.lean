module
public import ColumnLawIsometry
public import ColumnLawSigned
public import ColumnLawLift
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Set MeasureTheory MeasureTheory.Measure Real WithLp Matrix
open scoped Matrix

def signR (b : Bool) : ℝ := if b then -1 else 1
def signU (b : Bool) : unitary ℂ := if b then -1 else 1
theorem coe_signU (b : Bool) : (signU b : ℂ)=(signR b : ℂ) := by
  cases b <;> simp [signU,signR] <;> rfl

def allowed {n : ℕ} (a : Angles n) : Prop := ∀ j, a.1 j ∈ Icc (0:ℝ) 1
theorem measurable_allowed (n : ℕ) : MeasurableSet {a : Angles n | allowed a} := by
  change MeasurableSet {a : Angles n | ∀ j, a.1 j ∈ Icc (0:ℝ) 1}
  rw [setOf_forall]
  exact MeasurableSet.iInter fun j ↦ ((measurable_pi_apply j).comp measurable_fst) measurableSet_Icc

theorem allowed_ae (n : ℕ) : ∀ᵐ a ∂angleLaw n, allowed a := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ j ↦ Fin.elim0 j
  | succ n ih =>
    rw [angleLaw,ae_map_iff measurable_prependAngles.aemeasurable (measurable_allowed _)]
    filter_upwards [quasiMeasurePreserving_fst.ae (beta_interval_ae n),
      quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae ih)] with p hz hp
    intro j
    exact Fin.cases ⟨hz.1.le,hz.2.le⟩ (fun k ↦ hp k) j

def cosine {n : ℕ} (e : Fin n → Bool) (a : Angles n) (j : Fin n) := signR (e j) * √(a.1 j)
def sine {n : ℕ} (d : Fin n → Bool) (a : Angles n) (j : Fin n) := signR (d j) * √(1-a.1 j)
theorem circle {n : ℕ} (e d : Fin n → Bool) (a : Angles n) (h : allowed a) (j : Fin n) :
    cosine e a j ^2+sine d a j ^2=1 := by
  have hz := h j
  have sc (b : Bool) : signR b ^2=1 := by cases b <;> norm_num [signR]
  simp [cosine,sine,mul_pow,sc,Real.sq_sqrt hz.1,Real.sq_sqrt (sub_nonneg.mpr hz.2)]

def layerMatrix {n : ℕ} (e d : Fin n → Bool) (a : Angles n) : U (Fin (n+1)) := by
  classical
  exact if h : allowed a then QECMean.matrixAction.symm
    (layerIsometry (cosine e a) (sine d a) a.2 (circle e d a h)) else 1

theorem layer_action {n : ℕ} (e d : Fin n → Bool) (a : Angles n) (h : allowed a)
    (x : Fin (n+1) → ℂ) :
    (layerMatrix e d a : Matrix _ _ ℂ) *ᵥ x = layerAction (cosine e a) (sine d a) a.2 x := by
  have hh := QECMean.matrixAction_coordinates (layerMatrix e d a) (toLp 2 x)
  rw [layerMatrix, dif_pos h, MulEquiv.apply_symm_apply,layerIsometry_coordinates] at hh
  simpa only [layerMatrix,dif_pos h] using hh.symm

theorem layer_column {n : ℕ} (e d : Fin n → Bool) (a : Angles n) (h : allowed a) :
    (layerMatrix e d a : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).col 0 = signedColumn n (signU ∘ e) (signU ∘ d) a := by
  have ha : (Pi.single 0 (1:ℂ) : Fin (n+1) → ℂ)=firstAxis n := by
    funext i
    exact Fin.cases (by simp [firstAxis]) (fun j ↦ by simp [firstAxis, Fin.succ_ne_zero]) i
  rw [← mulVec_single_one,layer_action _ _ _ h,ha]
  funext i
  simp [layerAction,signedColumn,sweepColumn,cosine,sine,Function.comp_def,coe_signU]

private theorem meas_sweep {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (c s : Ω → Fin n → ℂ) (x : Ω → Fin (n+1) → ℂ)
    (hc : Measurable c) (hs : Measurable s) (hx : Measurable x) :
    Measurable (fun p ↦ sweep n (c p) (s p) (x p)) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    let y (p : Ω) := rotateHead (c p 0) (s p 0) (x p)
    have hy : Measurable y := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;>
        simp [y,rotateHead,Fin.tail] <;> fun_prop
    have tail (f : Ω → Fin (n+1) → ℂ) (hf : Measurable f) : Measurable (fun p ↦ Fin.tail (f p)) := by
      apply measurable_pi_iff.mpr; exact fun j ↦ (measurable_pi_apply j.succ).comp hf
    have hy' : Measurable (fun p ↦ Fin.tail (y p)) := by
      apply measurable_pi_iff.mpr; exact fun j ↦ (measurable_pi_apply j.succ).comp hy
    have ht := ih _ _ _ (tail c hc) (tail s hs) hy'
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Measurable (fun p ↦ y p 0)
      exact (measurable_pi_apply 0).comp hy
    · change Measurable (fun p ↦ sweep n (Fin.tail (c p)) (Fin.tail (s p)) (Fin.tail (y p)) j)
      exact (measurable_pi_apply j).comp ht

theorem measurable_layer {n : ℕ} (e d : Fin n → Bool)
    [MeasurableSpace (U (Fin (n+1)))] [BorelSpace (U (Fin (n+1)))] :
    Measurable (layerMatrix e d) := by
  classical
  letI : MeasurableSpace (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :=
    inferInstanceAs (MeasurableSpace (Fin (n+1) → Fin (n+1) → ℂ))
  letI : BorelSpace (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :=
    inferInstanceAs (BorelSpace (Fin (n+1) → Fin (n+1) → ℂ))
  have hm (x : Fin (n+1) → ℂ) : Measurable (fun a : Angles n ↦ layerAction (cosine e a) (sine d a) a.2 x) := by
    have sw := meas_sweep n (fun a : Angles n ↦ fun j ↦ (cosine e a j:ℂ))
      (fun a : Angles n ↦ fun j ↦ (sine d a j:ℂ)) (fun _ ↦ x)
      (by unfold cosine; fun_prop) (by unfold sine; fun_prop) measurable_const
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_cis.comp ((measurable_pi_apply i).comp measurable_snd)).mul ((measurable_pi_apply i).comp sw)
  have hM : Measurable fun a : Angles n ↦ ((layerMatrix e d a : Matrix _ _ ℂ) : Fin (n+1) → Fin (n+1) → ℂ) := by
    apply measurable_pi_iff.mpr
    intro i; apply measurable_pi_iff.mpr; intro j
    let f := fun a : Angles n ↦ layerAction (cosine e a) (sine d a) a.2 (Pi.single j 1) i
    have bit (a : Angles n) : (layerMatrix e d a : Matrix _ _ ℂ) i j =
        if allowed a then f a else (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i j := by
      split_ifs with ha
      · have h := congrFun (layer_action e d a ha (Pi.single j 1)) i
        simpa [mulVec_single_one,f] using h
      · simp [layerMatrix,ha]
    simp_rw [bit]
    exact Measurable.ite (measurable_allowed _) ((measurable_pi_apply i).comp (hm _)) measurable_const
  have emb : Topology.IsEmbedding (fun A : U (Fin (n+1)) ↦ ((A : Matrix _ _ ℂ) : Fin (n+1) → Fin (n+1) → ℂ)) :=
    Topology.IsEmbedding.subtypeVal
  have rangeMeas : MeasurableSet (Set.range (fun A : U (Fin (n+1)) ↦
      ((A : Matrix _ _ ℂ) : Fin (n+1) → Fin (n+1) → ℂ))) := by
    rw [Subtype.range_coe_subtype]
    exact isClosed_unitary.measurableSet
  exact (emb.measurableEmbedding rangeMeas).measurable_comp_iff.mp hM

end QECC.ColumnLaw
