import FiveQubit.LogMinorantDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
An independent, exact polynomial certificate for the final Letter.
The positive denominator D and numerator N come from an order-eight
rational lower bound on minus the logarithm. The numerator of N/D-h
vanishes at one. Its quotient by (1-x) has strictly positive Bernstein
coefficients on three subintervals. The identities below are checked
directly over the reals, with no root isolation or numerical logarithms.
-/
noncomputable section
namespace FiveQubit.Final
open FiveQubit.LogMinorant

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def h (x : ℝ) : ℝ :=
  (30750 - 103384*x + 182890*x^2 - 175592*x^3 + 65336*x^4) / 10000

def quotientPoly (x : ℝ) : ℝ :=
  495750 + 4154814*x^1 - 54189780*x^2 - 26560332*x^3
  + 841244004*x^4 - 379587132*x^5 - 2721500580*x^6 + 617714940*x^7
  + 2584487178*x^8 + 929033154*x^9 + 85496208*x^10 + 1372056*x^11

theorem factorization (x : ℝ) :
    210000 * (N x - h x * D x) = (1-x)*quotientPoly x := by
  unfold N D h quotientPoly
  ring

private theorem positive_0 (x : ℝ) (hl : 0 ≤ 10000*x) (hr : 10000*x < 2154) :
    0 < quotientPoly x := by
  let s := 2154 - 10000*x
  let t := 10000*x - 0
  have hs : 0 < s := sub_pos.mpr hr
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have he : 21540000^11 * quotientPoly x =
      49575000000000000000000000000000000000000000000000*s^11 +
      634819693560000000000000000000000000000000000000000*s^10*t^1 +
      3370146746297520000000000000000000000000000000000000*s^9*t^2 +
      9917765248089413635200000000000000000000000000000000*s^8*t^3 +
      18016546643814312624666240000000000000000000000000000*s^7*t^4 +
      21084639494866106747040392832000000000000000000000000*s^6*t^5 +
      15960452009574696955830450997632000000000000000000000*s^5*t^6 +
      7555666126042321539038748674564889600000000000000000*s^4*t^7 +
      2034014881187307009568787237698356791808000000000000*s^3*t^8 +
      238142524920614752355847137486657073064857600000000*s^2*t^9 +
      330366956092418218179434658288641214248878080000*s^1*t^10 +
      32566705871988680213838279516217423406896103424*t^11 := by
    unfold quotientPoly s t
    ring
  have hp : 0 < 21540000^11 * quotientPoly x := by
    rw [he]
    positivity
  exact pos_of_mul_pos_right hp (by positivity)

private theorem positive_2154 (x : ℝ) (hl : 2154 ≤ 10000*x) (hr : 10000*x < 5609) :
    0 < quotientPoly x := by
  let s := 5609 - 10000*x
  let t := 10000*x - 2154
  have hs : 0 < s := sub_pos.mpr hr
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have he : 34550000^11 * quotientPoly x =
      32566705871988680213838279516217423406896103424*s^11 +
      402931918429212923260752675712090720312074706944*s^10*t^1 +
      611038023978359524705339809601433893479642219909120*s^9*t^2 +
      5898328548137405419140808470835130591835091282114560*s^8*t^3 +
      24086901759475702192377279210951146757102655738091520*s^7*t^4 +
      53931680137394836613345653257005835064985740692722688*s^6*t^5 +
      71573140895973687196540983701448992457677510804648448*s^5*t^6 +
      56361291081223950217236069326597689179523064551806720*s^4*t^7 +
      24420693855561608334960878737566140445233112490810560*s^3*t^8 +
      4511141364622490636507239771979160523405106696053920*s^2*t^9 +
      12601867645248949992510612687011637524783792272464*s^1*t^10 +
      1566054991452433211241875273143223422240785055704*t^11 := by
    unfold quotientPoly s t
    ring
  have hp : 0 < 34550000^11 * quotientPoly x := by
    rw [he]
    positivity
  exact pos_of_mul_pos_right hp (by positivity)

private theorem positive_5609 (x : ℝ) (hl : 5609 ≤ 10000*x) (hr : 10000*x < 10000) :
    0 < quotientPoly x := by
  let s := 10000 - 10000*x
  let t := 10000*x - 5609
  have hs : 0 < s := sub_pos.mpr hr
  have ht : 0 ≤ t := sub_nonneg.mpr hl
  have he : 43910000^11 * quotientPoly x =
      1566054991452433211241875273143223422240785055704*s^11 +
      23104237702461812246693831263453238873686704240000*s^10*t^1 +
      7366955826983702082140194485099577888327314600000000*s^9*t^2 +
      98101044683327594951950203954156029803044000000000000*s^8*t^3 +
      580297232309143624109727187725267798120000000000000000*s^7*t^4 +
      1983626922679791376503896519192395200000000000000000000*s^6*t^5 +
      4313316506374338085528564578612000000000000000000000000*s^5*t^6 +
      6187150056667634995926234480000000000000000000000000000*s^4*t^7 +
      5856096919006100393827200000000000000000000000000000000*s^3*t^8 +
      3527908038436397616000000000000000000000000000000000000*s^2*t^9 +
      1227945999079800000000000000000000000000000000000000000*s^1*t^10 +
      188216028000000000000000000000000000000000000000000000*t^11 := by
    unfold quotientPoly s t
    ring
  have hp : 0 < 43910000^11 * quotientPoly x := by
    rw [he]
    positivity
  exact pos_of_mul_pos_right hp (by positivity)

theorem quotient_positive {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : 0 < quotientPoly x := by
  rcases lt_or_ge (10000*x) 2154 with h₂|h₂
  · exact positive_0 x (by positivity) h₂
  rcases lt_or_ge (10000*x) 5609 with h₃|h₃
  · exact positive_2154 x h₂ h₃
  exact positive_5609 x h₃ (by linarith only [h1])

end FiveQubit.Final

#print axioms FiveQubit.Final.quotient_positive
