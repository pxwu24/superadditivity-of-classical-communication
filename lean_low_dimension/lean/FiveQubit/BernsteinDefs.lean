import FiveQubit.LogMinorantDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Homogeneous form of Eq. (S2).  For the two-value spectrum there are n
copies of x, m of y, and the remaining entries vanish.  The denominator
variable d makes each monomial have degree 21, allowing exact expansion
at positive integral multiples of interval endpoints. -/
namespace FiveQubit.Bernstein

open FiveQubit.LogMinorant

noncomputable section

def G (n m x y : ℝ) : ℝ :=
  let p2 := n*x^2 + m*y^2
  let p3 := n*x^3 + m*y^3
  let p4 := n*x^4 + m*y^4
  let p5 := n*x^5 + m*y^5
  (75787*p2 - 127580*p3 + 76641*p4 + 58795*p2^2 + 29267*p5 - 84425*p2*p3) / 10000

def cleared (n m x y : ℝ) : ℝ :=
  n*x*N x*D y + m*y*N y*D x + (G n m x y - 284849/100000)*D x*D y

def Dh (x d : ℝ) : ℝ :=
  d^8 + 64*x*d^7 + 784*x^2*d^6 + 3136*x^3*d^5 + 4900*x^4*d^4 +
    3136*x^5*d^3 + 784*x^6*d^2 + 64*x^7*d + x^8

def Nh (x d : ℝ) : ℝ :=
  2283*d^8 + 85632*x*d^7 + 625632*x^2*d^6 + 1185408*x^3*d^5 -
    1185408*x^5*d^3 - 625632*x^6*d^2 - 85632*x^7*d - 2283*x^8

def Gh (n m x y d : ℝ) : ℝ :=
  let p2 := n*x^2 + m*y^2
  let p3 := n*x^3 + m*y^3
  let p4 := n*x^4 + m*y^4
  let p5 := n*x^5 + m*y^5
  75787*d^3*p2 - 127580*d^2*p3 + 76641*d*p4 + 58795*d*p2^2 + 29267*p5 - 84425*p2*p3

def Ch (n m x y d : ℝ) : ℝ :=
  5000*d^4*(n*x*Nh x d*Dh y d + m*y*Nh y d*Dh x d) +
  (210*Gh n m x y d - 21*284849*d^5)*Dh x d*Dh y d

theorem Ch_scale (n m x y d : ℝ) :
    Ch n m (d*x) (d*y) d = 2100000*d^21*cleared n m x y := by
  have hd (a : ℝ) : Dh (d*a) d = d^8*D a := by unfold Dh D; ring
  have hn (a : ℝ) : Nh (d*a) d = 420*d^8*N a := by unfold Nh N; ring
  have hg : Gh n m (d*x) (d*y) d = 10000*d^5*G n m x y := by unfold Gh G; ring
  unfold Ch cleared
  rw [hd, hd, hn, hn, hg]
  ring

end
end FiveQubit.Bernstein
