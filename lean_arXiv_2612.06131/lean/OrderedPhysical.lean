import OrderedGates
import ColumnLawSample
import DetectorPhysical
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! The exact ordered selector evaluated on physical matrices. The size
parameters remain symbolic in the decoder, so the theorem never enumerates
the enormous lists. -/
namespace QECC.Construction
open MeasureTheory Finset QECDetector QECReal ColumnLaw
open scoped QECMean
noncomputable section

def toCircuitParameters : (n : ℕ) → GateParameters n → Parameters n
  | 0,p => p
  | n+1,p => (p.1,toCircuitParameters n p.2)

def physicalPlan (N n : ℕ) (h : n ≤ 2*N+1) : Plan (U (Fin (n+1))) :=
  mapPlan (circuitPlan N n h) (fun z => construct n (toCircuitParameters n z))

/-- The first control bit is the most significant binary digit. -/
def orderedControls : Mask ≃ Fin 32 :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

def topLevel : ℕ := 2^44-1
def fejerIndex : ℕ := 65*2^43
theorem printed_size : 2*fejerIndex+1=65*2^44+1 := by norm_num [fejerIndex]
theorem printed_support : topLevel ≤ 2*fejerIndex+1 := by norm_num [fejerIndex,topLevel]

def printedPhysical : Plan ArrayQ :=
  mapPlan (tabPlan 32 fun _ => tabPlan (2^17) fun _ => physicalPlan fejerIndex topLevel printed_support)
    (fun Q a => Q (orderedControls a))

def chosenArray : ArrayQ := chosen printedPhysical objective

/-- The sole missing scalar equation in this implication is the cubature
identity for the literal ordered decoder, evaluated against its full finite
Cartesian weights. -/
theorem printed_selected_of_mean
    (h : (∑ u, leafWeight printedPhysical.lists u * objective (printedPhysical.read u)) < 1) :
    successful chosenArray := successful_of_objective _ ((chosen_le_average printedPhysical objective).trans_lt h)

#print axioms printed_selected_of_mean
end
end QECC.Construction
