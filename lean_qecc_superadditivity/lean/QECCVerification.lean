import Lean.Util.CollectAxioms
import AlgebraicCoordinates
import AlgebraicEntries
import AlgebraicFunctions
import AlgebraicNodes
import AlgebraicObjective
import AlgebraicPlan
import BlockEnsembles
import BlockRates
import CapacityCertificate
import ChannelBridge
import CircuitDesign
import ColumnLawAngles
import ColumnLawBits
import ColumnLawCircuitWord
import ColumnLawDirection
import ColumnLawFull
import ColumnLawHaar
import ColumnLawIsometry
import ColumnLawLayer
import ColumnLawLift
import ColumnLawPolar
import ColumnLawProbability
import ColumnLawProduct
import ColumnLawRecursion
import ColumnLawSample
import ColumnLawSections
import ColumnLawSigned
import ColumnLawSplit
import ColumnLawStandard
import ColumnLawSweep
import ColumnLawWord
import Construction
import ConstructionAngular
import ConstructionCap
import ConstructionCode
import ConstructionColumnBlocks
import ConstructionFejer
import ConstructionGaussianCap
import ConstructionHaarExtension
import ConstructionPhases
import ConstructionPolynomial
import ConstructionProbability
import ConstructionQuadrature
import ConstructionRotations
import ConstructionSigns
import ConstructionSpectrum
import ConstructionUnitaryOrbit
import DecemberThree
import DesignMatrices
import Detector
import DetectorBorel
import DetectorCapLaw
import DetectorConditional
import DetectorEigen
import DetectorGaussian
import DetectorInstance
import DetectorJensen
import DetectorObjective
import DetectorOperator
import DetectorPhysical
import DetectorPolar
import DetectorRandom
import DetectorSpace
import DetectorSpectrum
import DetectorSphereCap
import DetectorWeightBound
import DressedWords
import EncodedWitness
import EntryEvaluation
import ExactComparisons
import ExplicitObjective
import Extension
import FlagBases
import FlagBlocks
import FlagCapacity
import FlagEndpoints
import FlagRateComparison
import FlagTensor
import FlagTensorOutput
import FullSelection
import GateDigitDistribution
import GateDigitFormula
import GateLayerCoordinate
import GateLayerDesign
import GateLayerDistribution
import GateLayerMoments
import GateLayerSections
import GateLayerState
import GateLayerTest
import GateLocalMeasures
import GateLocalRules
import GateLocalSections
import GatePhysicalDistribution
import GateQuadrature
import GateSandwich
import GateSections
import GateSignsIntegral
import GateTwoBlocks
import Gaussian
import HaarBudget
import HaarTrace
import HaarTraceAverage
import LabelGap
import LabelHolevo
import Letter
import ListsHybrid
import ListsMoments
import ListsPhysicalMoments
import ListsProduct
import ListsSelection
import ListsSignedMoment
import ListsWordEntries
import MatrixExtension
import MeanArray
import MeanAssembly
import MeanBudget
import MeanComparison
import MeanContinuity
import MeanDimension
import MeanForm
import MeanGaussian
import MeanGeometry
import MeanHaar
import MeanIntegration
import MeanJensen
import MeanLaw
import MeanMoment
import MeanOrbit
import MeanProduct
import MeanRadius
import MeanResult
import MeanScaled
import MeanTrace
import MultiCubature
import Numbers
import ObjectivePolynomial
import OneUse
import OpenWitness
import OperationalBound
import OperationalChannel
import OperationalChannelCapacity
import OperationalChannelWord
import OperationalDimension
import OperationalDirect
import OperationalEntropy
import OperationalEntropyEnsembleTypes
import OperationalEntropyEnsembles
import OperationalEntropyState
import OperationalMeasurement
import OperationalPhysical
import OrderedGates
import OrderedPhysical
import PairHolevo
import Pauli
import PauliHolevo
import PhysicalCapacity
import PhysicalHolevo
import PhysicalKraus
import PhysicalProducts
import PlanArray
import PlanComposition
import PlanDistribution
import PlanProductLaw
import PlanRegroup
import Radial
import RandomChannel
import RandomWitness
import RealAdapter
import RealAverage
import RealChannel
import RealCircuit
import RealCompression
import RealExample
import RealNorm
import RealSquare
import RealStabilizer
import Realification
import Regularization
import Sharp
import SharpComparison
import Single
import SingleChannel
import SingleDefect
import SingleDual
import SingleGram
import SingleHamming
import SingleOrthogonal
import SingleProjected
import SphereAlgebraic
import SphereCoordinateBases
import SphereFactor
import SphereMomentFormula
import SpherePolynomial
import SphereScalar
import SyndromeBound
import Tensor
import TensorChannel
import TensorLabel
import TensorLabelMinimum
import TensorLabelMixed
import TensorLabelOutput
import TensorLabelWitness
import TensorMinimum
import TensorMixing
import TensorOrder
import TensorReal
import TensorWitness
import TwoCapacityRates
import WordCapacity
import WordEndpoints
import WordKraus
import WordRates

open Lean in
run_cmd do
  let env ← getEnv
  let modules : Array String := #["AlgebraicCoordinates", "AlgebraicEntries", "AlgebraicFunctions", "AlgebraicNodes", "AlgebraicObjective", "AlgebraicPlan", "BlockEnsembles", "BlockRates", "CapacityCertificate", "ChannelBridge", "CircuitDesign", "ColumnLawAngles", "ColumnLawBits", "ColumnLawCircuitWord", "ColumnLawDirection", "ColumnLawFull", "ColumnLawHaar", "ColumnLawIsometry", "ColumnLawLayer", "ColumnLawLift", "ColumnLawPolar", "ColumnLawProbability", "ColumnLawProduct", "ColumnLawRecursion", "ColumnLawSample", "ColumnLawSections", "ColumnLawSigned", "ColumnLawSplit", "ColumnLawStandard", "ColumnLawSweep", "ColumnLawWord", "Construction", "ConstructionAngular", "ConstructionCap", "ConstructionCode", "ConstructionColumnBlocks", "ConstructionFejer", "ConstructionGaussianCap", "ConstructionHaarExtension", "ConstructionPhases", "ConstructionPolynomial", "ConstructionProbability", "ConstructionQuadrature", "ConstructionRotations", "ConstructionSigns", "ConstructionSpectrum", "ConstructionUnitaryOrbit", "DecemberThree", "DesignMatrices", "Detector", "DetectorBorel", "DetectorCapLaw", "DetectorConditional", "DetectorEigen", "DetectorGaussian", "DetectorInstance", "DetectorJensen", "DetectorObjective", "DetectorOperator", "DetectorPhysical", "DetectorPolar", "DetectorRandom", "DetectorSpace", "DetectorSpectrum", "DetectorSphereCap", "DetectorWeightBound", "DressedWords", "EncodedWitness", "EntryEvaluation", "ExactComparisons", "ExplicitObjective", "Extension", "FlagBases", "FlagBlocks", "FlagCapacity", "FlagEndpoints", "FlagRateComparison", "FlagTensor", "FlagTensorOutput", "FullSelection", "GateDigitDistribution", "GateDigitFormula", "GateLayerCoordinate", "GateLayerDesign", "GateLayerDistribution", "GateLayerMoments", "GateLayerSections", "GateLayerState", "GateLayerTest", "GateLocalMeasures", "GateLocalRules", "GateLocalSections", "GatePhysicalDistribution", "GateQuadrature", "GateSandwich", "GateSections", "GateSignsIntegral", "GateTwoBlocks", "Gaussian", "HaarBudget", "HaarTrace", "HaarTraceAverage", "LabelGap", "LabelHolevo", "Letter", "ListsHybrid", "ListsMoments", "ListsPhysicalMoments", "ListsProduct", "ListsSelection", "ListsSignedMoment", "ListsWordEntries", "MatrixExtension", "MeanArray", "MeanAssembly", "MeanBudget", "MeanComparison", "MeanContinuity", "MeanDimension", "MeanForm", "MeanGaussian", "MeanGeometry", "MeanHaar", "MeanIntegration", "MeanJensen", "MeanLaw", "MeanMoment", "MeanOrbit", "MeanProduct", "MeanRadius", "MeanResult", "MeanScaled", "MeanTrace", "MultiCubature", "Numbers", "ObjectivePolynomial", "OneUse", "OpenWitness", "OperationalBound", "OperationalChannel", "OperationalChannelCapacity", "OperationalChannelWord", "OperationalDimension", "OperationalDirect", "OperationalEntropy", "OperationalEntropyEnsembleTypes", "OperationalEntropyEnsembles", "OperationalEntropyState", "OperationalMeasurement", "OperationalPhysical", "OrderedGates", "OrderedPhysical", "PairHolevo", "Pauli", "PauliHolevo", "PhysicalCapacity", "PhysicalHolevo", "PhysicalKraus", "PhysicalProducts", "PlanArray", "PlanComposition", "PlanDistribution", "PlanProductLaw", "PlanRegroup", "Radial", "RandomChannel", "RandomWitness", "RealAdapter", "RealAverage", "RealChannel", "RealCircuit", "RealCompression", "RealExample", "RealNorm", "RealSquare", "RealStabilizer", "Realification", "Regularization", "Sharp", "SharpComparison", "Single", "SingleChannel", "SingleDefect", "SingleDual", "SingleGram", "SingleHamming", "SingleOrthogonal", "SingleProjected", "SphereAlgebraic", "SphereCoordinateBases", "SphereFactor", "SphereMomentFormula", "SpherePolynomial", "SphereScalar", "SyndromeBound", "Tensor", "TensorChannel", "TensorLabel", "TensorLabelMinimum", "TensorLabelMixed", "TensorLabelOutput", "TensorLabelWitness", "TensorMinimum", "TensorMixing", "TensorOrder", "TensorReal", "TensorWitness", "TwoCapacityRates", "WordCapacity", "WordEndpoints", "WordKraus", "WordRates"]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap String Nat := {}
  for mod in modules do
    let some idx := env.getModuleIdx? mod.toName | throwError "Missing module {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      let name := info.name
      match info with
      | .axiomInfo _ => throwError "Project axiom {name} in {mod}"
      | .thmInfo _ =>
        let deps ← collectAxioms name
        for ax in deps do
          unless allowed.contains ax do throwError "{name} uses unexpected axiom {ax}"
        counts := counts.insert mod (counts.getD mod 0 + 1)
      | _ => pure ()
  for mod in modules do
    let count := counts.getD mod 0

    logInfo m!"{mod}: {count} theorem declarations checked"
  let total := counts.toList.foldl (fun s entry => s + entry.2) 0
  logInfo m!"Checked transitive axioms of {total} theorem declarations in {modules.size} project modules. Only propext, Classical.choice and Quot.sound permitted."
