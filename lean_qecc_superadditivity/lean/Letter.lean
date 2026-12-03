import SingleDefect
import TensorOrder
import ChannelBridge
import Numbers
import QICLean.Algebra.OrthogonalProjection

/-! The Letter's general criterion and the numerical specialization. -/
namespace QECPaper
open QECVerification QECC.Tensor Matrix QECNumbers
open scoped Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n d : ℕ} [NeZero n] [NeZero d]

def codeDefect (U : I → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ) :=
  knillLaflammeDefect (fun i => (U i : Physical n) * J)

def productMinimum (U : I → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) :=
  writtenOrderMinimum (fun i => (U i : Physical n)) (fun i => Unitary.coe_star_mul_self (U i))
    (J*Jᴴ) (projection_props J hJ).1 (projection_props J hJ).2.1
    (by simp [NeZero.pos n]) Fintype.card_pos

/-- Every nonzero orthogonal projection has the representation used here,
and the number of columns is exactly its rank. -/
theorem every_code {P : Physical n} (hP : IsOrthogonalProjection P) (hnz : P ≠ 0) :
    ∃ (d : ℕ) (J : Matrix (Fin n) (Fin d) ℂ), 0 < d ∧ Jᴴ*J=1 ∧ J*Jᴴ=P ∧ P.rank=d := by
  obtain ⟨d,J,hJ,hP'⟩ := hP.exists_range_isometry
  have h₁ : J.rank = d := by
    apply le_antisymm (by simpa using Matrix.rank_le_card_width J)
    have h := Matrix.rank_mul_le_right Jᴴ J
    simpa [hJ] using h
  have h₂ : P.rank = d := by
    apply le_antisymm ((hP' ▸ Matrix.rank_mul_le_left J Jᴴ).trans h₁.le)
    have hJJ : P*J = J := by rw [← hP', Matrix.mul_assoc, hJ, Matrix.mul_one]
    have h := Matrix.rank_mul_le_left P J
    rwa [hJJ, h₁] at h
  refine ⟨d, J, ?_, hJ, hP', h₂⟩
  by_contra! h
  have hd0 : d=0 := by omega
  letI : IsEmpty (Fin d) := ⟨fun x => by have := x.isLt; omega⟩
  apply hnz
  rw [← hP']
  ext i j
  simp [Matrix.mul_apply]

/-- The general entropy bounds for the measured channel and its conjugate
product. The code is specified by any isometric basis J. -/
theorem theorem_one (U : I → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J = 1) (hk : 2 ≤ Fintype.card I)
    (hr : 1/(Fintype.card I : ℝ) ≤ (d:ℝ)/n) :
    let k : ℝ := Fintype.card I
    let r : ℝ := d/n
    let C := codeDefect U J
    let S₁ := projectedMinimum U J hJ
    let S₂ := productMinimum U J hJ
    Real.log k - Real.log (1+C^2/k) ≤ S₁ ∧
      S₂ ≤ 2*Real.log k - binaryD r (1/k)/k ∧
      (∀ c : ℝ, C ≤ c → c ≤ 1 →
        Real.log k - loss c/k ≤ S₁ ∧
        (binaryD r (1/k)-2*loss c)/k ≤ 2*S₁-S₂ ∧
        (2*loss c < binaryD r (1/k) → S₂ < 2*S₁)) := by
  dsimp only
  obtain ⟨one, sharp⟩ := one_use_theorem_one U J hJ
  have p := projection_props J hJ
  have two := twoTest_minimum_bound (fun i => (U i : Physical n))
    (fun i => Unitary.coe_star_mul_self (U i)) (J*Jᴴ) p.1 p.2.1 (d:ℝ)
    (by exact_mod_cast p.2.2) (by exact_mod_cast NeZero.pos d)
    (by simp [NeZero.pos n]) hk (by simpa using hr)
  have two' : productMinimum U J hJ ≤ 2*Real.log (Fintype.card I) -
      binaryD ((d:ℝ)/n) (1/Fintype.card I) / Fintype.card I := by
    simpa [productMinimum, writtenOrder_minimum_eq, binaryD] using two
  refine ⟨one, two', ?_⟩
  intro c hCc hc
  have hs := sharp c hCc hc
  have hg : QECSpectrum.g (-c) = loss c := by simp [QECSpectrum.g, loss, sub_eq_add_neg, add_comm]
  rw [hg] at hs
  have hgap : (binaryD ((d:ℝ)/n) (1/Fintype.card I) - 2*loss c)/Fintype.card I ≤
      2*projectedMinimum U J hJ - productMinimum U J hJ := by
    rw [sub_div, mul_div_assoc]
    linarith
  refine ⟨hs, hgap, ?_⟩
  intro h
  have hp : 0 < (binaryD ((d:ℝ)/n) (1/Fintype.card I)-2*loss c)/Fintype.card I :=
    div_pos (sub_pos.mpr h) (by exact_mod_cast Fintype.card_pos (α:=I))
  linarith

/-- The numerical conclusion for any code and errors of these dimensions
once the stated defect estimate has been proved for them. -/
theorem fifty_qubit_conditional
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) (hn : n=2^50) (hd : d=2^45) (hC : codeDefect U J ≤ 0.433) :
    gapBound ≤ 2*projectedMinimum U J hJ - productMinimum U J hJ ∧
    4/10^8 < 2*projectedMinimum U J hJ - productMinimum U J hJ := by
  have hrate : (d:ℝ)/n = 1/32 := by rw [hd,hn]; norm_num
  have ht := (theorem_one U J hJ (by simp) (by rw [hrate]; norm_num)).2.2
    0.433 hC (by norm_num)
  have h : gapBound ≤ 2*projectedMinimum U J hJ - productMinimum U J hJ := by
    simpa only [Fintype.card_fin, hrate, Nat.cast_pow, Nat.cast_ofNat, gapBound] using ht.2.1
  refine ⟨h, ?_⟩
  have hh := gap_interval.1
  norm_num at hh ⊢
  linarith

#print axioms every_code
#print axioms theorem_one
#print axioms fifty_qubit_conditional
end
end QECPaper
