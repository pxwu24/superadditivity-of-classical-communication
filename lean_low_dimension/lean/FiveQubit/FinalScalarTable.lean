import FiveQubit.FinalScalarBernstein
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact checks of the rational entries in the scalar proposition's
two-row table. This verification is independent of the sign certificate
on the whole interval in FinalScalarBernstein. -/
noncomputable section
namespace FiveQubit.Final
open Finset

def quartic (x : ℝ) : ℝ :=
  1 - 10.3384*x + 36.578*x^2 - 52.6776*x^3 + 26.1344*x^4

def slopeCeiling (l r : ℝ) : ℝ :=
  -10.3384 + 36.578*r - 52.6776*l^2 + 26.1344*r^3

def L20 (v : ℝ) : ℝ :=
  2 * ∑ j ∈ range 20, v^(2*j+1) / ((2:ℝ)*j+1)

def tableRow (l r lo₁ hi₁ lo₂ hi₂ m bound : ℝ) : Prop :=
  lo₁ < 1000000*quartic l ∧ 1000000*quartic l < hi₁ ∧
  lo₂ < 1000000*quartic r ∧ 1000000*quartic r < hi₂ ∧
  slopeCeiling l r < m ∧
  1000000*(h l - L20 ((1-r)/(1+r))) < bound

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem first_row :
    tableRow 0.215430 0.215431 0.14 0.15 (-0.73) (-0.72) (-4.64) (-8) := by
  norm_num [tableRow, quartic, slopeCeiling, h, L20, Finset.sum_range_succ]

theorem second_row :
    tableRow 0.560895 0.560896 0.09 0.10 (-0.48) (-0.47) (-1.78) (-19) := by
  norm_num [tableRow, quartic, slopeCeiling, h, L20, Finset.sum_range_succ]

end FiveQubit.Final

#print axioms FiveQubit.Final.first_row
#print axioms FiveQubit.Final.second_row
