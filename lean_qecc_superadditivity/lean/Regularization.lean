module
public import Mathlib.Analysis.Subadditive
public import Numbers
public section

namespace QECRegularization
open Filter Set
open scoped Topology

/-- Every block rate is a lower bound for the limiting rate of a bounded
superadditive sequence. Applied to optimized Holevo information, the two
hypotheses express product encoding and the dimension bound. -/
theorem block_rate {a : ℕ → ℝ} {R : ℝ}
    (superadd : ∀ m n, a m + a n ≤ a (m+n))
    (bounded : BddAbove (range fun n : ℕ => a n / n))
    (rate : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 R))
    {k : ℕ} (hk : k ≠ 0) : a k / k ≤ R := by
  have hs : Subadditive (fun n => -a n) := by
    intro m n
    linarith [superadd m n]
  have hb : BddBelow (range fun n : ℕ => -a n / n) := by
    obtain ⟨M,hM⟩ := bounded
    refine ⟨-M, ?_⟩
    rintro _ ⟨n,rfl⟩
    change -M ≤ -a n / n
    rw [neg_div]
    exact neg_le_neg (hM (mem_range_self n))
  have hr := hs.tendsto_lim hb
  have hn : Tendsto (fun n : ℕ => -a n / n) atTop (𝓝 (-R)) := by
    simpa [neg_div] using rate.neg
  have he := tendsto_nhds_unique hr hn
  have h := hs.lim_le_div hb hk
  change hs.lim ≤ -a k / k at h
  rw [he, neg_div] at h
  exact neg_le_neg_iff.mp h

theorem capacity_of_gap {a : ℕ → ℝ} {R s₁ s₂ logN : ℝ}
    (superadd : ∀ m n, a m + a n ≤ a (m+n))
    (bounded : BddAbove (range fun n : ℕ => a n / n))
    (rate : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 R))
    (ident₁ : a 1 = logN - s₁) (ident₂ : a 2 = 2*logN - s₂)
    (gap : QECNumbers.gapBound ≤ 2*s₁-s₂) :
    a 2 / 2 ≤ R ∧ a 1 + 2/10^8 < R := by
  have h : a 2 / 2 ≤ R := by simpa using block_rate superadd bounded rate (k:=2) (by decide)
  exact ⟨h, QECNumbers.gap_to_capacity gap ident₁ ident₂ h⟩

#print axioms capacity_of_gap
end QECRegularization
