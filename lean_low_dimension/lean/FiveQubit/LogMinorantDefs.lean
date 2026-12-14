import Mathlib.Basic.Real.Basic

/-! The order-eight numerator and denominator used in Appendix A.
The common factor 420 clears all rational coefficients of the numerator. -/
namespace FiveQubit.LogMinorant

noncomputable def D (x : ℝ) : ℝ :=
  1 + 64*x + 784*x^2 + 3136*x^3 + 4900*x^4 + 3136*x^5 + 784*x^6 + 64*x^7 + x^8

noncomputable def N (x : ℝ) : ℝ :=
  (2283 + 85632*x + 625632*x^2 + 1185408*x^3 - 1185408*x^5 - 625632*x^6 -
   85632*x^7 - 2283*x^8) / 420

end FiveQubit.LogMinorant
