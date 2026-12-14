import FiveQubit.BernsteinCert
import FiveQubit.BernsteinTransfer

/-! The ten possible ordered pairs of multiplicities give twelve
intervals. Only the pairs (2,1) and (3,1) need a subdivision. -/
namespace FiveQubit.Bernstein

open FiveQubit.LogMinorant

theorem cleared_nonneg (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hnm : n + m ≤ 5)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (h : (n:ℝ)*x + (m:ℝ)*y = 1) :
    0 ≤ (n:ℝ)*x*N x*D y + (m:ℝ)*y*N y*D x +
      (G n m x y - 284849/100000)*D x*D y := by
  change 0 ≤ cleared n m x y
  have cases :
    (n = 1 ∧ m = 1) ∨
    (n = 1 ∧ m = 2) ∨
    (n = 1 ∧ m = 3) ∨
    (n = 1 ∧ m = 4) ∨
    (n = 2 ∧ m = 1) ∨
    (n = 2 ∧ m = 2) ∨
    (n = 2 ∧ m = 3) ∨
    (n = 3 ∧ m = 1) ∨
    (n = 3 ∧ m = 2) ∨
    (n = 4 ∧ m = 1) := by omega
  rcases cases with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals norm_num only [Nat.cast_ofNat, Nat.cast_one] at h ⊢
  · exact fromCert 1 1 0 1 2 1 2 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_110
  · exact fromCert 1 2 0 2 3 2 6 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_120
  · exact fromCert 1 3 0 3 4 3 12 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_130
  · exact fromCert 1 4 0 4 5 4 20 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_140
  · rcases le_total (10000*x) 1909 with ht | ht
    · exact fromCert 2 1 0 1909 10000 6182 10000 x y
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h (by linarith) (by linarith) cert_210
    · exact fromCert 2 1 5727 10000 18546 10000 30000 x y
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h (by linarith) (by linarith) cert_211
  · exact fromCert 2 2 0 1 2 1 4 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_220
  · exact fromCert 2 3 0 3 5 3 15 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_230
  · rcases le_total (2500*x) 413 with ht | ht
    · exact fromCert 3 1 0 413 2500 1261 2500 x y
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h (by linarith) (by linarith) cert_310
    · exact fromCert 3 1 413 625 1261 625 2500 x y
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h (by linarith) (by linarith) cert_311
  · exact fromCert 3 2 0 2 5 2 10 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_320
  · exact fromCert 4 1 0 1 5 1 5 x y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h (by linarith) (by linarith) cert_410

end FiveQubit.Bernstein

