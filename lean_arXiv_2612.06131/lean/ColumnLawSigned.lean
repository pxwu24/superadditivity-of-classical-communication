module
public import ColumnLawAngles
public import ColumnLawHaar
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open MeasureTheory MeasureTheory.Measure Real Matrix WithLp
open scoped Matrix

/-- The sign on each output coordinate consists of the cosine sign at that
coordinate and the sine signs of all the rotations preceding it. -/
def outputMask : (n : ℕ) → (Fin n → unitary ℂ) → (Fin n → unitary ℂ) → Fin (n+1) → unitary ℂ
  | 0,_,_ => fun _ ↦ 1
  | n+1,e,d => Fin.cons (e 0) (fun j ↦ d 0 * outputMask n (Fin.tail e) (Fin.tail d) j)

def maskVec {I : Type*} (s : I → unitary ℂ) (x : I → ℂ) := fun i ↦ (s i : ℂ) * x i
@[fun_prop] theorem maskVec_meas {I : Type*} (s : I → unitary ℂ) :
    Measurable (maskVec s) := by unfold maskVec; fun_prop

def signedColumn (n : ℕ) (e d : Fin n → unitary ℂ) (a : Angles n) :=
  sweepColumn n (fun j ↦ (e j : ℂ) * (√(a.1 j) : ℂ))
    (fun j ↦ (d j : ℂ) * (√(1-a.1 j) : ℂ)) a.2

theorem signed_as_mask (n : ℕ) (e d : Fin n → unitary ℂ) (a : Angles n) :
    signedColumn n e d a = maskVec (outputMask n e d) (unsignedColumn n a) := by
  induction n with
  | zero =>
    funext i
    simp [signedColumn, unsignedColumn, sweepColumn, sweep, maskVec, outputMask]
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [signedColumn,unsignedColumn,sweepColumn_succ,maskVec,outputMask,mul_assoc]
    · simp only [signedColumn,unsignedColumn,sweepColumn_succ,maskVec,outputMask,Fin.cons_succ,
        Pi.smul_apply,smul_eq_mul,Submonoid.coe_mul]
      let t : Angles n := (Fin.tail a.1,Fin.tail a.2)
      change (d 0:ℂ) * (√(1-a.1 0):ℂ) * signedColumn n (Fin.tail e) (Fin.tail d) t j =
        (d 0:ℂ) * (outputMask n (Fin.tail e) (Fin.tail d) j : ℂ) * ((√(1-a.1 0):ℂ) * unsignedColumn n t j)
      rw [ih]
      unfold maskVec
      ring

private def maskMatrix {I : Type*} [Fintype I] [DecidableEq I] (s : I → unitary ℂ) :
    unitary (Matrix I I ℂ) := by
  refine ⟨diagonal (fun j ↦ (s j:ℂ)),?_⟩
  constructor
  · change (diagonal _)ᴴ * diagonal _ = _
    simp [diagonal_mul_diagonal]
    exact funext fun j ↦ Unitary.coe_star_mul_self (s j)
  · change diagonal _ * (diagonal _)ᴴ = _
    simp [diagonal_mul_diagonal]
    exact funext fun j ↦ Unitary.coe_mul_star_self (s j)

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "V" => EuclideanSpace ℂ I
local notation "G" => unitary (Matrix I I ℂ)

/-- The Haar column is unchanged by all fixed coordinate signs. Thus the
fair random signs in the original circuit can be conditioned on arbitrarily. -/
theorem mask_column [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant]
    (s : I → unitary ℂ) : (column n).map (maskVec s) = column n := by
  let x : V := EuclideanSpace.single 0 1
  have hx : ‖x‖=1 := by simp [x]
  let O (U : G) := ofLp (QECMean.matrixAction U x)
  have ho : Measurable O := (standard_coordinates I).measurable.comp
    ((QECMean.continuous_matrixAct (fun u : G ↦ u) (fun _ ↦ x) continuous_id continuous_const).measurable)
  have co : column n = μ.map O := stick_breaking_haar_column μ x hx
  rw [co,Measure.map_map (maskVec_meas _) ho]
  let D := maskMatrix s
  have h (U : G) : maskVec s (O U) = O (D*U) := by
    unfold O
    rw [_root_.map_mul]
    change maskVec s _ = ofLp (QECMean.matrixAction D (QECMean.matrixAction U x))
    rw [QECMean.matrixAction_coordinates D (QECMean.matrixAction U x)]
    change maskVec s (ofLp (QECMean.matrixAction U x)) =
      diagonal (fun j ↦ (s j:ℂ)) *ᵥ ofLp (QECMean.matrixAction U x)
    funext i
    exact (mulVec_diagonal (fun j : I ↦ (s j:ℂ)) (ofLp (QECMean.matrixAction U x)) i).symm
  rw [show maskVec s ∘ O = O ∘ (D*·) from funext h,
    ← Measure.map_map ho (measurable_const_mul D), (measurePreserving_mul_left μ D).map_eq]

/-- The first column of the signed physical gate sweep has the Haar
first-column law, for every allowed choice of the cosine and sine signs. -/
theorem signed_sweep_haar [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant]
    (e d : Fin n → unitary ℂ) (x : V) (hx : ‖x‖=1) :
    (angleLaw n).map (signedColumn n e d) = μ.map (fun U : G ↦ ofLp (QECMean.matrixAction U x)) := by
  rw [show signedColumn n e d = maskVec (outputMask n e d) ∘ unsignedColumn n from funext (signed_as_mask n e d),
    ← Measure.map_map (maskVec_meas _) (measurable_unsigned n), (unsigned_sweep_law n).map_eq,
    mask_column μ, stick_breaking_haar_column μ x hx]

end QECC.ColumnLaw
