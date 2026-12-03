module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section

/-! The sharp one-use spectral estimate, with both endpoint cases. -/
namespace QECSpectrum
open Real Set Finset
noncomputable def g (z : ℝ) := (1+z) * Real.log (1+z) - z

theorem sum_div_const {ι : Type*} [Fintype ι] (v : ι → ℝ) (a : ℝ) :
    (∑ i, v i) / a = ∑ i, v i / a := by simp [div_eq_mul_inv, sum_mul]

private theorem mono_Icc {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f' t) : MonotoneOn f (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hp t (interior_subset ht)

private theorem dg (a t : ℝ) (h : 0 < 1 + a*t) :
    HasDerivAt (fun s : ℝ => g (a*s)) (a * log (1+a*t)) t := by
  have ha := (hasDerivAt_id t).const_mul a
  have hb := ha.const_add 1
  have hder := ((Real.hasDerivAt_mul_log h.ne').comp t hb).sub ha
  convert hder using 1
  · rfl
  · ring

/-- Compare the curvatures along the paths t ↦ tz and t ↦ -tc. -/
theorem g_majorant {c z : ℝ} (hc : 0 < c) (hc1 : c < 1) (hz : -c ≤ z) :
    g z ≤ (z^2 / c^2) * g (-c) := by
  let q := z^2 / c^2
  let F := fun t : ℝ => q * g (-c*t) - g (z*t)
  let D := fun t : ℝ => q * (-c * log (1 + -c*t)) - z * log (1+z*t)
  let D₂ := fun t : ℝ => z^2 / (1 + -c*t) - z^2 / (1+z*t)
  have hden (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < 1 + -c*t ∧ 1 + -c*t ≤ 1+z*t := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
    · linarith [mul_le_mul_of_nonneg_right hz ht.1]
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (D t) t := by
    have ⟨a,b⟩ := hden t ht
    exact ((dg (-c) t a).const_mul q).sub (dg z t (a.trans_le b))
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt D (D₂ t) t := by
    have ⟨a,b⟩ := hden t ht
    have hb := a.trans_le b
    have derivLog (v : ℝ) (hv : 0 < 1+v*t) :
        HasDerivAt (fun s : ℝ => log (1+v*s)) (v / (1+v*t)) t := by
      simpa [id, div_eq_mul_inv, mul_comm] using
        ((((hasDerivAt_id t).const_mul v).const_add 1).log hv.ne')
    have hh := (((derivLog (-c) a).const_mul (-c)).const_mul q).sub
      ((derivLog z hb).const_mul z)
    convert hh using 1
    dsimp [D₂, q]
    field_simp [a.ne', hb.ne', hc.ne']
  have mD : MonotoneOn D (Icc 0 1) := mono_Icc hD fun t ht => by
    have ⟨ha,hb⟩ := hden t ht
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg z) ha hb)
  have mF : MonotoneOn F (Icc 0 1) := mono_Icc hF fun t ht => by
    have h := mD (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) ht ht.1
    simpa [D] using h
  have h := mF (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) zero_le_one
  simpa [F, q, g, sub_nonneg] using h

theorem g_nonneg {z : ℝ} (hz : 0 < 1+z) : 0 ≤ g z := by
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hz) hz.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hz.ne'] at h
  unfold g
  linarith

theorem sum_g_le_loss {ι : Type*} [Fintype ι] (z : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hdev : ∑ i, (z i)^2 ≤ c^2) :
    ∑ i, g (z i) ≤ g (-c) := by
  classical
  have hsq (i : ι) : (z i)^2 ≤ c^2 :=
    (single_le_sum (fun j _ => sq_nonneg (z j)) (mem_univ i)).trans hdev
  have hlo (i : ι) : -c ≤ z i := by nlinarith [hsq i, sq_nonneg (c+z i)]
  rcases eq_or_lt_of_le hc with h0 | hc
  · subst c
    have hz (i : ι) : z i = 0 := by nlinarith [hsq i, sq_nonneg (z i)]
    simp [hz, g]
  rcases eq_or_lt_of_le hc1 with h1 | hc1
  · subst c
    have hg (i : ι) : g (z i) ≤ (z i)^2 := by
      by_cases h : 1+z i = 0
      · have hh : z i = -1 := by linarith
        simp [hh, g]
      have hp : 0 < 1 + z i := lt_of_le_of_ne (by linarith [hlo i]) (Ne.symm h)
      have v := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
      unfold g
      nlinarith
    calc (∑ i, g (z i)) ≤ ∑ i, (z i)^2 := sum_le_sum fun i _ => hg i
         _ ≤ _ := by simpa [g] using hdev
  have hnon := g_nonneg (z := -c) (by linarith)
  calc (∑ i, g (z i)) ≤ ∑ i, ((z i)^2 / c^2) * g (-c) :=
          sum_le_sum fun i _ => g_majorant hc hc1 (hlo i)
       _ = ((∑ i, (z i)^2) / c^2) * g (-c) := by rw [← sum_mul, sum_div_const]
       _ ≤ 1 * g (-c) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : 0 < c^2)).mpr hdev) hnon
       _ = _ := one_mul _

#print axioms sum_g_le_loss
end QECSpectrum
