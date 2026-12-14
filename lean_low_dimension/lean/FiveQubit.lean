import FiveQubit.FinalManuscript
import FiveQubit.FinalLiftSectors
import FiveQubit.FinalLiftSDP
import FiveQubit.FinalGeneralResolution
import FiveQubit.FinalPairAmplitude
import FiveQubit.FinalPairPrep
import FiveQubit.FinalPairSurvival
import FiveQubit.FinalGateAlgebra
import FiveQubit.FinalGateSpectrum
import FiveQubit.FinalGateDecoder
import FiveQubit.FinalPuritySpectrum
import FiveQubit.FinalPurityTensor
import FiveQubit.FinalPurityBarrier
import FiveQubit.FinalPurityGram
import FiveQubit.FinalScalarTable
import FiveQubit.ParityCross
import FiveQubit.ParityBlock
import FiveQubit.Mean
import Lean.Util.CollectAxioms

/-! This check rejects any use of an axiom other than the usual foundations,
including admissions and generated native-computation axioms. The assumptions
in theorem statements must still be inspected. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for entry in env.header.modules, dat in env.header.moduleData do
    if (`FiveQubit).isPrefixOf entry.module then
      modules := modules + 1
      for c in dat.constants do
        if let .axiomInfo _ := c then
          throwError "Local axiom declaration: {c.name}"
        if c.isUnsafe || c.isPartial then continue
        if let .thmInfo _ := c then theorems := theorems + 1
        decls := decls + 1
        for a in ← Lean.collectAxioms c.name do
          if !allowed.contains a then
            throwError "Unexpected axiom {a} in {c.name}"
  if modules != 111 then throwError "Check that all 111 proof modules are imported"
  logInfo m!"Axiom check passed across {modules} modules, {decls} safe declarations and {theorems} theorem constants (including generated auxiliaries)."


#print FiveQubit.FinalCertificate.SDPBound
#print FiveQubit.Final.DualInequality
#print FiveQubit.Manuscript.TheoremOne
#check FiveQubit.Manuscript.main
#check FiveQubit.Manuscript.from_dual_witness
#check FiveQubit.Manuscript.from_sector_checks
#print FiveQubit.FinalCertificate.Checks
#print FiveQubit.FinalCertificate.BlockChecks
#print axioms FiveQubit.Final.scalar
#print axioms FiveQubit.Final.moment_class
#print axioms FiveQubit.Final.explicit_fits
#print axioms FiveQubit.Final.sdp_bound
#print axioms FiveQubit.Final.Weyl.moment_commutes
#print axioms FiveQubit.Final.Weyl.checks_of_compressions
#print axioms FiveQubit.FinalGate.power
#print axioms FiveQubit.FinalGate.letter_formula
#print axioms FiveQubit.FinalGate.Coding.reliable
#print axioms FiveQubit.FinalPair.output_spectrum
#print axioms FiveQubit.FinalPair.decoder
#print axioms FiveQubit.FinalPurity.purity_shortfall
#print axioms FiveQubit.FinalPurity.testN_chi
#print axioms FiveQubit.FinalPurity.gram_spectrum
#print axioms FiveQubit.Fold.chi_nats_pure
#print axioms FiveQubit.General.chi_uses
#print axioms FiveQubit.GeneralSDP.estimate_of_resolution
#print axioms FiveQubit.Parity.cross_block
#print axioms FiveQubit.FinalCertificate.witness_psd
#print axioms FiveQubit.FinalCertificate.ceilings
#print axioms FiveQubit.FinalCertificate.of_sdp
#print axioms FiveQubit.Letter.strict
#print axioms FiveQubit.Manuscript.two_copy
#print axioms FiveQubit.Manuscript.main
#print axioms FiveQubit.Manuscript.from_dual_witness
#print axioms FiveQubit.Manuscript.from_sector_checks
