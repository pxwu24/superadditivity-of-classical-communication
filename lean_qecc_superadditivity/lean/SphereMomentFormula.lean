import SphereFactor
import Mathlib.Tactic

noncomputable section
namespace QECSphereMoments
open Finset Set Metric Real MeasureTheory
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Fintype I]

theorem radius_even (b : ℕ) :
    radiusIntegral E (2*b) = radiusIntegral E 0 * (ladder (Module.finrank ℝ E) b : ℝ) / 2^b := by
  rw [radius_factor,radius_factor, Nat.cast_mul,Nat.cast_ofNat, gamma_step _ _ Module.finrank_pos]
  push_cast; ring

theorem radius_zero (B : OrthonormalBasis I ℝ E) :
    radiusIntegral E 0 = ∏ _ : I, scalarMoment 0 := by
  simpa [monomial,radiusIntegral] using cartesian_moment B (fun _ ↦ 0)

/-- The mixed moment vanishes whenever any exponent is odd. -/
theorem odd_sphere_moment (B : OrthonormalBasis I ℝ E) (a : I → ℕ) (i : I) (h : Odd (a i)) :
    (∫ u : sphere (0:E) 1, monomial B a u.val ∂QECDetector.sphereLaw E) = 0 := by
  rw [sphere_raw,Finset.prod_eq_zero (mem_univ i) (scalar_odd _ h),zero_div]

/-- The exact printed real-sphere moment, with the odd double factorial
in the numerator written as the product 1·3·...·(2b-1). -/
theorem even_sphere_moment (B : OrthonormalBasis I ℝ E) (b : I → ℕ) :
    (∫ u : sphere (0:E) 1, monomial B (fun i ↦ 2*b i) u.val ∂QECDetector.sphereLaw E) =
      ((∏ i, ladder 1 (b i) : ℕ):ℝ) / (ladder (Module.finrank ℝ E) (∑ i,b i) : ℝ) := by
  rw [sphere_raw, ← Finset.mul_sum,radius_even,radius_zero B]
  have base : scalarMoment 0 = Gamma (1/2) := by simpa [ladder] using scalar_even 0
  simp only [scalar_even,base,Finset.prod_div_distrib,Finset.prod_mul_distrib,Nat.cast_prod,
    Finset.prod_pow_eq_pow_sum]
  have hg : Gamma (1/2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd : (ladder (Module.finrank ℝ E) (∑ i,b i):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ladder_pos Module.finrank_pos _).ne'
  simp only [Finset.prod_const,Finset.card_univ]
  field_simp

theorem rational_sphere_moment (B : OrthonormalBasis I ℝ E) (a : I → ℕ) :
    ∃ q : ℚ, (∫ u : sphere (0:E) 1, monomial B a u.val ∂QECDetector.sphereLaw E) = (q:ℝ) := by
  by_cases h : ∃ i, Odd (a i)
  · obtain ⟨i,hi⟩ := h
    exact ⟨0,by rw [odd_sphere_moment B a i hi]; norm_num⟩
  · let b (i : I) := a i / 2
    have he : a = fun i ↦ 2*b i := by
      funext i
      have hev : Even (a i) := Nat.not_odd_iff_even.mp (fun hi ↦ h ⟨i,hi⟩)
      obtain ⟨k,hk⟩ := hev
      dsimp [b]; omega
    refine ⟨((∏ i, ladder 1 (b i) : ℕ):ℚ) / (ladder (Module.finrank ℝ E) (∑ i,b i):ℚ),?_⟩
    conv_lhs => rw [he,even_sphere_moment]
    simp only [Rat.cast_div,Rat.cast_natCast]

end QECSphereMoments
