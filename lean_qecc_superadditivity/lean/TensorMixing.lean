import Tensor
import QICLean.Analysis.EntropySubadditivity

/-! The quantum mixing estimate used for the diagonal and off-diagonal errors. -/

open scoped Matrix ComplexOrder BigOperators
open Matrix Finset
namespace QECC.Tensor

variable {N J : Type*} [Fintype N] [DecidableEq N] [Fintype J]

/-- Entropy of a weighted mixture consisting of one density matrix and a finite
family of pure states, with common off-diagonal weight. -/
theorem grouped_quantum_mixing (σ : Matrix N N ℂ) (hσ : σ.PosSemidef) (ht : σ.trace = 1)
    (ρ : J → Matrix N N ℂ) (hρ : ∀ j, (ρ j).PosSemidef)
    (htρ : ∀ j, (ρ j).trace = 1) (hpure : ∀ j, (ρ j).rank ≤ 1)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    vonNeumannEntropy (u • σ + ∑ j, v • ρ j)
      ((hσ.smul hu).add (Matrix.posSemidef_sum univ (fun j _ => (hρ j).smul hv))).1 ≤
      Real.negMulLog u + (Fintype.card J : ℝ) * Real.negMulLog v +
      u * vonNeumannEntropy σ hσ.1 := by
  classical
  have hadd := vonNeumannEntropy_add_le (hσ.smul hu)
    (Matrix.posSemidef_sum univ (fun j _ => (hρ j).smul hv))
  have hsum := vonNeumannEntropy_sum_le univ (fun j => v • ρ j) (fun j => (hρ j).smul hv)
  rw [vonNeumannEntropy_real_smul u hσ.1 (hσ.smul hu).1, ht, Complex.one_re, mul_one] at hadd
  have hterm (j : J) :
      vonNeumannEntropy (v • ρ j) ((hρ j).smul hv).1 = Real.negMulLog v := by
    rw [vonNeumannEntropy_real_smul v (hρ j).1 ((hρ j).smul hv).1, vonNeumannEntropy_eq_zero_of_rank_le_one
      (hρ j) (htρ j) (hpure j), htρ j]
    simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

/-- Two-use entropy of the **actual weighted output matrix**, given the diagonal
state's entropy as the Shannon entropy of a k-point spectrum containing a heavy atom. -/
theorem two_use_grouped_output {I : Type*} [Fintype I] (hk : 2 ≤ Fintype.card I)
    (hc : Fintype.card J = Fintype.card I * (Fintype.card I - 1))
    (σ : Matrix N N ℂ) (hσ : σ.PosSemidef) (ht : σ.trace = 1)
    (ρ : J → Matrix N N ℂ) (hρ : ∀ j, (ρ j).PosSemidef)
    (htρ : ∀ j, (ρ j).trace = 1) (hpure : ∀ j, (ρ j).rank ≤ 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hdiag : vonNeumannEntropy σ hσ.1 = ∑ i, Real.negMulLog (p i))
    {r : ℝ} (hr : 1 / (Fintype.card I : ℝ) ≤ r) (hheavy : ∃ a, r ≤ p a) :
    let k : ℝ := Fintype.card I
    vonNeumannEntropy (k⁻¹ • σ + ∑ j, (k^2)⁻¹ • ρ j)
      ((hσ.smul (by positivity : 0 ≤ k⁻¹)).add
        (Matrix.posSemidef_sum univ (fun j _ => (hρ j).smul (by positivity : 0 ≤ (k^2)⁻¹)))).1
      ≤ 2 * Real.log k -
        (r * Real.log (r / (1 / k)) + (1-r) * Real.log ((1-r) / (1-1/k))) / k := by
  dsimp only
  obtain ⟨a, ha⟩ := hheavy
  apply two_use_of_mixing_bound p hp hsum a hk hr ha
  refine (grouped_quantum_mixing σ hσ ht ρ hρ htρ hpure _ _ (by positivity) (by positivity)).trans_eq ?_
  rw [hdiag, hc, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card I by omega)]
  simp only [Real.negMulLog, Real.log_inv, Real.log_pow, Nat.cast_one]
  have hk0 : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card I ≠ 0)
  field_simp
  ring

#print axioms grouped_quantum_mixing
#print axioms two_use_grouped_output

/-- A unit-vector test of a Hermitian matrix lower-bounds some eigenvalue. -/
theorem exists_heavy_eigenvalue (B : Matrix N N ℂ) (hB : B.IsHermitian)
    (x : N → ℂ) (hx : star x ⬝ᵥ x = 1) {r : ℝ}
    (h : r ≤ (star x ⬝ᵥ (B *ᵥ x)).re) : ∃ a, r ≤ hB.eigenvalues a := by
  classical
  by_contra! small
  let U : Matrix N N ℂ := hB.eigenvectorUnitary
  let D : Matrix N N ℂ := diagonal fun i => (hB.eigenvalues i : ℂ)
  have hdec : U * D * star U = B := hB.spectral_form.symm
  have hunit : U * star U = 1 := Unitary.coe_mul_star_self _
  have hunit' : IsUnit U := Unitary.isUnit_coe
  have hdpos : ((r : ℂ) • (1 : Matrix N N ℂ) - D).PosDef := by
    have hdiag : (r : ℂ) • (1 : Matrix N N ℂ) - D =
        diagonal (fun i => ((r - hB.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [D]
      · simp [D, hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast sub_pos.mpr (small i)
  have hs : ((r : ℂ) • (1 : Matrix N N ℂ) - B).PosDef := by
    have hp := hunit'.posDef_star_right_conjugate_iff.mpr hdpos
    simpa [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hunit, hdec] using hp
  have hx0 : x ≠ 0 := by
    intro eq
    simp [eq] at hx
  have hh := hs.re_dotProduct_pos hx0
  change 0 < (star x ⬝ᵥ (((r : ℂ) • (1 : Matrix N N ℂ) - B) *ᵥ x)).re at hh
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hx, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hh
  linarith

/-- The two-use bound for a grouped ensemble from its diagonal amplitude matrix,
the normalized test vector and Rayleigh bound. No eigenvalue or entropy bound
is assumed. -/
theorem two_use_of_gram_witness {I : Type*} [Fintype I] [DecidableEq I]
    (hk : 2 ≤ Fintype.card I)
    (hc : Fintype.card J = Fintype.card I * (Fintype.card I - 1))
    (V : Matrix N I ℂ) (ht : (V * Vᴴ).trace = 1)
    (ρ : J → Matrix N N ℂ) (hρ : ∀ j, (ρ j).PosSemidef)
    (htρ : ∀ j, (ρ j).trace = 1) (hpure : ∀ j, (ρ j).rank ≤ 1)
    (x : I → ℂ) (hx : star x ⬝ᵥ x = 1)
    {r : ℝ} (hr : 1 / (Fintype.card I : ℝ) ≤ r)
    (hw : r ≤ (star x ⬝ᵥ ((Vᴴ * V) *ᵥ x)).re) :
    let k : ℝ := Fintype.card I
    vonNeumannEntropy (k⁻¹ • (V * Vᴴ) + ∑ j, (k^2)⁻¹ • ρ j)
      (((Matrix.posSemidef_self_mul_conjTranspose V).smul (by positivity : 0 ≤ k⁻¹)).add
        (Matrix.posSemidef_sum univ (fun j _ => (hρ j).smul (by positivity : 0 ≤ (k^2)⁻¹)))).1
      ≤ 2 * Real.log k -
        (r * Real.log (r / (1 / k)) + (1-r) * Real.log ((1-r) / (1-1/k))) / k := by
  have hG := Matrix.posSemidef_conjTranspose_mul_self V
  have htG : (Vᴴ * V).trace = 1 := by rw [Matrix.trace_mul_comm, ht]
  apply two_use_grouped_output hk hc _ (Matrix.posSemidef_self_mul_conjTranspose V) ht
    ρ hρ htρ hpure hG.1.eigenvalues hG.eigenvalues_nonneg
    (posSemidef_trace_one_eigenvalues_sum_one hG htG)
  · exact vonNeumannEntropy_mul_comm V Vᴴ _ _
  · exact hr
  · exact exists_heavy_eigenvalue _ hG.1 x hx hw

#print axioms two_use_of_gram_witness
end QECC.Tensor
