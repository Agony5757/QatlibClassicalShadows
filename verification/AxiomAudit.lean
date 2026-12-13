module

import Lean
import all QatlibClassicalShadows.Papers.BrickShad23.ComparisonThresholds
import all QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
import all QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
import all QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
import all QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
import all QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
import all QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
import all QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator
import all QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
import all QatlibClassicalShadows.Papers.BrickShad23.ThreeDesignVariance
import all QatlibClassicalShadows.Papers.BrickShad23.VarianceAndCopies
import all QatlibClassicalShadows.Papers.CvShadowPrec22.MatrixBernsteinAndSingleMode
import all QatlibClassicalShadows.Papers.CvShadowPrec22.MultimodeAndLocalBounds
import all QatlibClassicalShadows.Papers.CvShadowPrec22.PNRAndParityShadows
import all QatlibClassicalShadows.Papers.ElbenRandMeas19.BlochAndTomography
import all QatlibClassicalShadows.Papers.ElbenRandMeas19.HigherMomentsAndError
import all QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
import all QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMomentSupport
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexMixedQuad
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexRealMatrix
import all QatlibClassicalShadows.Papers.EquatStabSh25.IndependentRoots
import all QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit
import all QatlibClassicalShadows.Papers.EquatStabSh25.PairedBudget
import all QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
import all QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
import all QatlibClassicalShadows.Papers.EquatStabSh25.StateInjectionNoise
import all QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentContract
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
import all QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
import all QatlibClassicalShadows.Papers.EquatStabSh25.FrameCompleteness
import all QatlibClassicalShadows.Papers.EquatStabSh25.LowOrderMoments
import all QatlibClassicalShadows.Papers.EquatStabSh25.MatrixParametrization
import all QatlibClassicalShadows.Papers.EquatStabSh25.OperatorMoment
import all QatlibClassicalShadows.Papers.EquatStabSh25.PairedConfidence
import all QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParity
import all QatlibClassicalShadows.Papers.EquatStabSh25.PhysicalConfidence
import all QatlibClassicalShadows.Papers.EquatStabSh25.PureStateAverage
import all QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseVariance
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
import all QatlibClassicalShadows.Papers.EquatStabSh25.RealTensorMoment
import all QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
import all QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
import all QatlibClassicalShadows.Papers.EquatStabSh25.TargetOverlap
import all QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds
import all QatlibClassicalShadows.Papers.EquatStabSh25.UniformDiagonal
import all QatlibClassicalShadows.Papers.GenFrameShad23.CovariantShadowsAndSamples
import all QatlibClassicalShadows.Papers.GenFrameShad23.FrameOperatorsAndDuals
import all QatlibClassicalShadows.Papers.GenFrameShad23.TightFramesAndBounds
import all QatlibClassicalShadows.Papers.HighPrecShad24.BalancedShadows
import all QatlibClassicalShadows.Papers.HighPrecShad24.RandomProjectionReduction
import all QatlibClassicalShadows.Papers.HighPrecShad24.SplittingAndMainTheorem
import all QatlibClassicalShadows.Papers.HuHamShad21.ChannelAndReconstruction
import all QatlibClassicalShadows.Papers.HuHamShad21.SampleComplexityAndNonlinear
import all QatlibClassicalShadows.Papers.HuHamShad21.VarianceFormFactors
import all QatlibClassicalShadows.Papers.MinCliffMUB24.CircuitGram
import all QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
import all QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
import all QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
import all QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments
import all QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
import all QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
import all QatlibClassicalShadows.Papers.MinCliffMUB24.MaskSchedule
import all QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
import all QatlibClassicalShadows.Papers.MinCliffMUB24.MinimalityChannel
import all QatlibClassicalShadows.Papers.MinCliffMUB24.OffDiagonalAndBiased
import all QatlibClassicalShadows.Papers.MinCliffMUB24.ShadowMoments
import all QatlibClassicalShadows.Papers.MinCliffMUB24.StabilizerAndAlgorithm
import all QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks
import all QatlibClassicalShadows.Papers.MinCliffMUB24.WalshReadout
import all QatlibClassicalShadows.Papers.ModmdShadow25.KoopmanGramAndDMD
import all QatlibClassicalShadows.Papers.ModmdShadow25.LowRankShadows
import all QatlibClassicalShadows.Papers.ModmdShadow25.SpectralConvergence
import all QatlibClassicalShadows.Papers.ProjectedCS25.ClassicalShadowMSE
import all QatlibClassicalShadows.Papers.ProjectedCS25.RestrictedNetConcentration
import all QatlibClassicalShadows.Papers.ProjectedCS25.StructuredProjectionsAndMPO
import all QatlibClassicalShadows.Papers.RandomQFI21.RamseyAndGHZCircuits
import all QatlibClassicalShadows.Papers.RandomQFI21.RandomUnitaryEstimators
import all QatlibClassicalShadows.Papers.RandomQFI21.SuperfidelityAndQFI
import all QatlibClassicalShadows.Papers.SketchTomo26.LocalPerturbationAndGlobalBound
import all QatlibClassicalShadows.Papers.SketchTomo26.MinimaxLowerBound
import all QatlibClassicalShadows.Papers.SketchTomo26.PauliSketchAndEstimation

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations := 0
  let mut modules := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`QatlibClassicalShadows).isPrefixOf modName do continue
    modules := modules + 1
    for decl in data.constNames do
      declarations := declarations + 1
      let axioms ← collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"unexpected axiom '{axiomName}' in '{decl}'"
  if declarations == 0 then
    throwError "no project declarations audited"
  IO.println s!"AXIOM_AUDIT_OK modules={modules} declarations={declarations}"
