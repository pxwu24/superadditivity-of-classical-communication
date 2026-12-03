import Std

set_option maxRecDepth 8192

/-! A concrete distinction between the displayed label-output variant and simply
retaining the register of Fig. 2(b). Real rational entries suffice. The state
of two binary registers is indexed by (label,system) on the row and column. -/
namespace QECC.LabelExample

abbrev QubitMatrix := Bool → Bool → Rat
abbrev TwoQubitMatrix := (Bool × Bool) → (Bool × Bool) → Rat

def identityMatrix : QubitMatrix := fun a b => if a == b then 1 else 0
def phaseMatrix : QubitMatrix := fun a b => if a == b then (if a then 1 else -1) else 0
def errorMatrix (label : Bool) : QubitMatrix := if label then phaseMatrix else identityMatrix
def acceptProjection : QubitMatrix := fun a b => if !a && !b then 1 else 0
def rejectedState : QubitMatrix := fun a b => if a && b then 1 else 0
def plusState : QubitMatrix := fun _ _ => 1/2
def mixedState : QubitMatrix := fun a b => identityMatrix a b / 2
def matrixMul (A B : QubitMatrix) : QubitMatrix :=
  fun a b => A a false * B false b + A a true * B true b
def tensor (A B : QubitMatrix) : TwoQubitMatrix :=
  fun i j => A i.1 j.1 * B i.2 j.2
def traceSystem (R : TwoQubitMatrix) : QubitMatrix :=
  fun a b => R (a,false) (b,false) + R (a,true) (b,true)
def depolarizeSystem (R : TwoQubitMatrix) : TwoQubitMatrix :=
  tensor (traceSystem R) mixedState

/-- Coherently choosing one of I and diag(-1,1). Each block is UᵢρUⱼ†/2.
Both unitaries are real diagonal and fix the rejected vector |1⟩. -/
def afterErrors (rho : QubitMatrix) : TwoQubitMatrix :=
  fun i j => (matrixMul (matrixMul (errorMatrix i.1) rho) (errorMatrix j.1)) i.2 j.2 / 2

theorem errors_are_involutions (i : Bool) :
    matrixMul (errorMatrix i) (errorMatrix i) = identityMatrix := by
  funext a b
  cases i <;> cases a <;> cases b <;> decide +kernel

theorem rejected_with_certainty :
    matrixMul acceptProjection rejectedState = (fun _ _ => 0) := by
  funext a b
  cases a <;> cases b <;> decide +kernel

theorem retained_label :
    traceSystem (depolarizeSystem (afterErrors rejectedState)) = plusState := by
  funext a b
  cases a <;> cases b <;> decide +kernel

/-- The retained register differs from the prescribed I₂/2 reject output
in the (0,1) entry, which is 1/2 instead of zero. -/
theorem retained_label_ne_reject_rule :
    traceSystem (depolarizeSystem (afterErrors rejectedState)) ≠ mixedState := by
  rw [retained_label]
  intro h
  have h01 := congrFun (congrFun h false) true
  exact (by decide +kernel : plusState false true ≠ mixedState false true) h01

#print axioms errors_are_involutions
#print axioms rejected_with_certainty
#print axioms retained_label
#print axioms retained_label_ne_reject_rule

end QECC.LabelExample
