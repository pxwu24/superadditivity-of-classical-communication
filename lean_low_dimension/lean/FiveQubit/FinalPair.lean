import FiveQubit.FinalGateDefs
import FiveQubit.Measurement
import FiveQubit.Bell
import Mathlib.Tactic.LinearCombination

/-!
# The two-copy calculation in the final Letter
The indices i,j count powers of J. The old field coordinates are recovered
by idx. All determinant and decoding checks are in the prime field, with
no approximate tests of ranks, phases, or entropies.
-/

namespace FiveQubit.FinalPair
open FiveQubit.Geometry FiveQubit.FinalGate FiveQubit.Readout
open Matrix ZMod AddChar Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Four entries of the mixed matrix in row order. -/
def d₁₁ (i j : Flag) : F := -α i-α j
def d₁₂ (i j : Flag) (c : F) : F := c*β i+2*β j
def d₂₁ (i j : Flag) (c : F) : F := 2*c*β i+β j
def d₂₂ (i j : Flag) (c : F) : F := -c^2*α i-α j

def dt (i j : Flag) (c : F) (z : K) : K :=
  (d₁₁ i j*z.1+d₂₁ i j c*z.2, d₁₂ i j c*z.1+d₂₂ i j c*z.2)

def det (i j : Flag) (c : F) := d₁₁ i j*d₂₂ i j c - d₁₂ i j c*d₂₁ i j c

theorem determinant : ∀ i j c, det i j c = (1+c^2)*(α i*α j-2) := by decide +kernel
theorem offdiag : ∀ i j c, d₁₂ i j c ≠ 0 ∨ d₂₁ i j c ≠ 0 := by decide +kernel
theorem singular : ∀ i j c, det i j c = 0 ↔ c = 2 ∨ c = -2 := by decide +kernel

/-- A prescribed direction for each difference of powers. -/
def axis (i j : Flag) : K :=
  match j-i with
  | 0 => (0,1)
  | 1 => (1,4)
  | 2 => (1,3)
  | 3 => (1,0)
  | 4 => (1,2)
  | 5 => (1,1)

def delta (i j : Flag) : K :=
  let k := axis i j
  (k.1,(k.2+α j*k.1)/β j)

def qform (i j : Flag) (c : F) (z : K) : F :=
  (α i-α j/2)*z.1^2 + (c*β i+β j)*z.1*z.2 + (α j-c^2*α i/2)*z.2^2

def gradient (i j : Flag) (c : F) (x : K) : K :=
  (2*(α i-α j/2)*x.1 + (c*β i+β j)*x.2,
   (c*β i+β j)*x.1 + 2*(α j-c^2*α i/2)*x.2)

def eta (i j : Flag) : K := gradient i j 2 (delta i j)

def message (j : Flag) (w : K) : K := (w.2+α j*w.1,-β j*w.1)
def inner (x y : K) := x.1*y.1+x.2*y.2

theorem axis_key : ∀ i j, axis i j = key (idx i) (idx j) := by decide +kernel
theorem delta_kernel : ∀ i j, dt i j 2 (delta i j) = (0,0) := by decide +kernel
theorem delta_nonzero : ∀ i j, delta i j ≠ (0,0) := by decide +kernel
theorem axis_eta : ∀ i j, ((delta i j).1,2*(eta i j).1) = axis i j := by decide +kernel
theorem partner_eta : ∀ i j, ((delta i j).2,2*(eta i j).2) =
    partner (idx i) (idx j) := by decide +kernel

theorem decoder_symbol : ∀ i j w, -inner (message j w) (delta i j) =
    Geometry.read (axis i j) w := by decide +kernel

theorem kernel_line : ∀ i j z,
    dt i j 2 z = (0,0) ↔ ∃ t : F, z = scale t (delta i j) := by decide +kernel

theorem kernel_unit : ∀ i j c z, (c = 1 ∨ c = -1) →
    (dt i j c z = (0,0) ↔ z = (0,0)) := by decide +kernel

def gaussPhase (a b c y t : F) := a*(y^2-c^2*t^2/2) + c*b*y*t
def expn (i j : Flag) (c : F) (z w : K) :=
  gaussPhase (α i) (β i) c (z.1+2*w.1) (z.2+w.2) +
  gaussPhase (α j) (β j) 1 (z.2+2*w.2) (z.1+w.1)

private theorem polarization (a b c x y u v : F) :
    gaussPhase a b c (x+2*u) (y+v) =
      gaussPhase a b c x y + gaussPhase a b c (2*u) v +
      (-a*x*u-c^2*a*y*v+c*b*x*v+2*c*b*y*u) := by
  have h5 : (5:F)=0 := by decide
  apply twice_inj
  unfold gaussPhase
  have h (t : F) : 2 * (t / 2) = t := by rw [mul_div_cancel₀ _ (by decide : (2:F)≠0)]
  linear_combination (2*a*x*u) * h5 - a * h (c^2*(y+v)^2) + a * h (c^2*y^2) + a * h (c^2*v^2)

/-- The exact mixed phase zᵀDw, keeping the pure phases on each side. -/
theorem mixed (i j : Flag) (c : F) (z w : K) :
    expn i j c z w = qform i j c z + expn i j c 0 w + inner (dt i j c z) w := by
  unfold expn
  rw [polarization,polarization (α j)]
  simp only [qform,inner,dt,d₁₁,d₂₁,d₁₂,d₂₂,gaussPhase,Prod.fst_zero,Prod.snd_zero,zero_add]
  ring

theorem quad_shift (i j : Flag) (c : F) (x z : K) (a : F) :
    qform i j c (z+scale a x)-qform i j c z =
      a * inner (gradient i j c x) (z + scale (a/2) x) := by
  have h2 : 2 * (a / 2) = a := by rw [mul_div_cancel₀ _ (by decide : (2:F)≠0)]
  let q := qform i j c x
  have h := congrArg (fun t : F => -a * q * t) h2
  simp only [q,qform,gradient,inner,scale,Prod.fst_add,Prod.snd_add] at *
  linear_combination h

def msgExp (i j : Flag) (w z u : K) :=
  gaussPhase (α i) (β i) 2 (z.1+2*u.1) (z.2+u.2) +
  gaussPhase (α j) (β j) 1 (z.2+2*u.2) (z.1+u.1-w.1) + w.2*(z.1+u.1)

theorem msg_mixed (i j : Flag) (w z u : K) :
    msgExp i j w z u = qform i j 2 z + inner (message j w) z +
      msgExp i j w 0 u + inner (dt i j 2 z) u := by
  have h := mixed i j 2 z u
  simp only [expn,msgExp,message,inner,gaussPhase,Prod.fst_zero,Prod.snd_zero] at *
  have h2 : 2 * ((2 : F)⁻¹) = 1 := mul_inv_cancel₀ (by decide)
  linear_combination h + (z.1 * α j * w.1) * h2

/-- The retained state is the precise scaled Fourier projection of the Letter. -/
theorem decoder (i j : Flag) (w : K) :
    (Gates.pair (Gates.word w) (idx i,idx j)).mat =
    (25:ℂ)⁻¹ • ∑ a : F,
      stdAddChar (a * inner (message j w) (delta i j)) •
        W (scale a ((delta i j).1,2*(eta i j).1))
          (scale a ((delta i j).2,2*(eta i j).2)) := by
  rw [Joint.pair_output, selected, rho, partner_eta, axis_eta, ← axis_key]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← decoder_symbol,neg_mul_neg]

theorem readout (i j : Flag) (w : K) (s : F) :
    Measurement.probability (idx i) (idx j) w s =
      if (axis i j).2*w.1 - (axis i j).1*w.2 = s then 1 else 0 := by
  rw [Measurement.deterministic,axis_key]
  rfl

theorem entropy (i j : Flag) (w : K) :
    (Gates.pair (Gates.word w) (idx i,idx j)).entropy = Real.log 5 :=
  Joint.pair_entropy _ _ _

theorem opposite : ∀ i j : Flag, flag (idx j) = bar (flag (idx i)) ↔ i+j=0 := by
  decide +kernel

theorem bell (i j : Flag) :
    (Gates.pair Bell.input (Gates.ofFin (idx i), Gates.ofFin (idx j))).entropy =
    if i+j=0 then 0 else Real.log 25 := by
  simp only [Bell.bell_entropy, opposite]

end
end FiveQubit.FinalPair

#print axioms FiveQubit.FinalPair.determinant
#print axioms FiveQubit.FinalPair.mixed
#print axioms FiveQubit.FinalPair.decoder
#print axioms FiveQubit.FinalPair.entropy
