import FiveQubit.Dual

/-!
# Error transfer and assembly of the dual certificate

The norm used here is the Euclidean operator norm. The entries of
the residual matrices and the intertwining identities are hypotheses.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace FiveQubit.Dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A squared Hilbert–Schmidt bound controls the Euclidean operator norm. -/
theorem opNorm_of_sq_sum {A : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ r ^ 2) : ‖A‖ ≤ r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖x j‖ ^ 2) := by
      apply sum_le_sum
      intro i _
      change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
      have h : ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
        simpa only [norm_mul] using norm_sum_le (univ : Finset ι) (fun j => A i j * x j)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖x j‖))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _)

/-- The component test on the computed residual in each small block. -/
theorem computed_residual {A : Matrix ι ι ℂ} (hn : Fintype.card ι ≤ 195)
    (hr : ∀ i j, |(A i j).re| ≤ 1 / 2^31) (hi : ∀ i j, |(A i j).im| ≤ 1 / 2^31) :
    ‖A‖ ≤ 0.0000002 := by
  have h (i j : ι) : ‖A i j‖ ≤ 2 / 2^31 := by
    calc
      _ ≤ |(A i j).re| + |(A i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2^31 + 1 / 2^31 := add_le_add (hr i j) (hi i j)
      _ = _ := by norm_num
  apply opNorm_of_sq_sum (by norm_num)
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ((2:ℝ)/2^31)^2 :=
      sum_le_sum (fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)
    _ ≤ 195 * (195 * ((2:ℝ)/2^31)^2) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card ι : ℝ) ≤ 195 := by exact_mod_cast hn
      gcongr
    _ ≤ _ := by norm_num

/-- Separate exact residual and integer-grid error. -/
theorem residual_with_rounding {A e : Matrix ι ι ℂ} (hn : Fintype.card ι ≤ 195)
    (hr : ∀ i j, |(A i j).re| ≤ 1 / 2^31) (hi : ∀ i j, |(A i j).im| ≤ 1 / 2^31)
    (he : ‖e‖ ≤ (9*195+2*195*4)/2^45) : ‖A + e‖ ≤ 0.000001 := by
  exact (norm_add_le _ _).trans ((add_le_add (computed_residual hn hr hi) he).trans (by norm_num))

/-- Assembly with 25 representative tests and 625 translation sectors. -/
theorem certificate_from_blocks
    {n : Fin 25 → Type} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (p : Fin 625 → Fin 25) 
    {A : Matrix ι ι ℂ}
    (U : (i : Fin 625) → Matrix ι (n (p i)) ℂ)
    (B R rot cmp mom res : (k : Fin 25) → Matrix (n k) (n k) ℂ)
    (hI : ∑ i, U i * (U i)ᴴ = (1 : Matrix ι ι ℂ))
    (hA : ∀ i, A * U i = U i * B (p i))
    (hB : ∀ k, (B k).IsHermitian)
    (h : ∀ k, B k + R k * (R k)ᴴ - (2.04320 : ℝ) • 1 =
                 rot k + cmp k + mom k + res k)
    (hr : ∀ k, ‖rot k‖ ≤ 0.000005) (hc : ∀ k, ‖cmp k‖ ≤ 0.000004)
    (hm : ∀ k, ‖mom k‖ ≤ 0.000001) (hd : ∀ k, ‖res k‖ ≤ 0.000001) :
    ((2.04322 : ℝ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  apply sector_bound p U B hI hA
  intro k
  exact residual_block (hB k) (R k) (rot k) (cmp k) (mom k) (res k)
    (h k) (hr k) (hc k) (hm k) (hd k)

end FiveQubit.Dual

#print axioms FiveQubit.Dual.residual_with_rounding
#print axioms FiveQubit.Dual.certificate_from_blocks

