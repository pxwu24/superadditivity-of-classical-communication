import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The five-variable objective in Appendix A. -/
namespace FiveQubit.Cubic

noncomputable def G (a b c d e : ℝ) : ℝ :=
  let p2 := a^2 + b^2 + c^2 + d^2 + e^2
  let p3 := a^3 + b^3 + c^3 + d^3 + e^3
  let p4 := a^4 + b^4 + c^4 + d^4 + e^4
  let p5 := a^5 + b^5 + c^5 + d^5 + e^5
  (75787*p2 - 127580*p3 + 76641*p4 + 58795*p2^2 + 29267*p5 - 84425*p2*p3) / 10000

noncomputable def obj (a b c d e : ℝ) : ℝ :=
  -a*Real.log a + -b*Real.log b + -c*Real.log c +
    -d*Real.log d + -e*Real.log e + G a b c d e

end FiveQubit.Cubic
