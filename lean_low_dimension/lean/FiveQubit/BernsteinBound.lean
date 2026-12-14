import FiveQubit.Bernstein
import FiveQubit.LogMinorant

/-! The analytic minorant and the twelve exact polynomial identities
together establish Eq. (23) for every spectrum with at most two positive
levels, represented by two blocks (the smaller level may be zero). -/
namespace FiveQubit.Bernstein

theorem twoValue (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hnm : n + m ≤ 5)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (h : (n:ℝ)*x + (m:ℝ)*y = 1) :
    284849/100000 ≤ (n:ℝ)*(-x*Real.log x) + (m:ℝ)*(-y*Real.log y) + G n m x y := by
  exact FiveQubit.LogMinorant.two_value_bound
    (by exact_mod_cast (Nat.succ_le_of_lt hn)) (by exact_mod_cast (Nat.succ_le_of_lt hm))
    hx hxy h (cleared_nonneg n m hn hm hnm x y hx hxy h)

end FiveQubit.Bernstein

