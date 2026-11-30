/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ArctanProgram
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ArctanSeries
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.AutomaticCoefficientPreparation
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.AutomaticPhysicalPoissonValue
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.AutomaticPoissonValue
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedAngularPreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedCorrectedPreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedCorrectionPreparation
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CachedMeanPreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedPhasePreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedReferencePreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CachedTransportPreparation
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleyAnalysis
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleyBudget
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleyError
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleyExecution
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleyIntegers
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CayleySource
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CircleLog
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CircleLogReconstruction
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CisApproximation
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CisProgram
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CisSeries
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CoarseSeedAtlas
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CoefficientGridExecution
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CoefficientQuadrature
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CoefficientSampling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CollarGluing
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ComplexCube
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ComplexGrid
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ComplexLipschitz
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ComplexQuadrature
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ComplexTensor
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ConnectionPeriod
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.ConnectionPoisson
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ConnectionSampleExecution
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ConnectionSamplePlan
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ConstantGaugeEnergy
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.CubicCutoffExecution
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CutoffPolynomial
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CutoffReciprocal
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CutoffTransition
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.CutoffWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.DiskObstruction
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.EffectiveSeedTransition
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Existence
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.FibreDifferential
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.FinitePoissonPlan
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorBumpFamily
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCisBackendCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCisLoopCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCodeFamilyCompiler
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorComplexCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCubeJets
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCutoffBudgetCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorCutoffRowCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorEncodedExecution
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprBoundCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprCodec
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprCompiler
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprDiffCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprMachineBasis
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprMachineExecution
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprOrderBoundCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprRawApprox
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorExprWordCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorFlatApproxCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorFlatApproximation
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorFlatPolynomialCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorFullNegativeExpCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorJetApproximation
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorJetSyntax
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorLiftConnection
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorMeanSign
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorNegativeExpBackendCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorNegativeExpCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorProgramAmplitude
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorProgramSource
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorProgramSourceCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorRationalCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorRationalScalarCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorReferenceMean
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorSourceCodeCoverage
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorSourceCodeObstruction
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorSourceRawCode
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorSourceSyntax
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorSpinFamily
public import Qatlib.Concepts.EffectiveGauge.CodedFloor.FloorTypedCode
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ForwardConnectionSample
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierCoefficient
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierCoefficientList
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierDecay
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierEnergyTail
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierFiniteCoefficient
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierHigherEnergy
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierIntegrationByParts
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierMean
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierMode
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierModeApproximation
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierModeBounds
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierPeriodExecution
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierRegularity
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierResidualEnergy
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierResidualParseval
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierSeries
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FourierSummability
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FrequencyEnergyTail
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FrequencyGridExecution
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.FrequencyShell
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Gauge
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.GaugeArtifactDecode
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.GaugeArtifactH1Bound
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.GaugeArtifactPhysicalH1
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.GaugeArtifactPolynomial
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.GaugeCoefficientBudget
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.GaugeCoefficientGrid
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.GaugeCoordinates
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.GaugeFourierArtifact
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.GaugeGridExecution
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.GaugePositivePhase
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.GaugeSpectralBudget
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.GaugeSpectralPlan
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.GaugeUniqueness
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.GaugeWordBound
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.HarmonicConnection
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Holonomy
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.HopfFibre
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.HopfSectionObstruction
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.HorizontalFamily
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.InhomogeneousTransport
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.IntegerGauge
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.IntegerWinding
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.LatticeSumBound
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.LinearGaugeClassification
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanCell
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanCube
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanIntegral
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanInterval
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanLipschitz
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanQuadrature
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.MeanTensor
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.MixedTime
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Model
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.NegativeExpProgram
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.NegativeExpSeries
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.NormalizedGaugeSampling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.OriginalSeedAtlas
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBankBudget
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBankControl
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBankExecution
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBankMachine
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompressionTest
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundFieldControl
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundFieldExecution
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundMachineCall
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundOrientation
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundThresholdBudget
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundThresholdControl
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundThresholdExecution
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundThresholdOrder
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundZeroRetention
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBankBudget
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBankControl
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBankExecution
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBankMachine
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundEmitter
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundSourceCall
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundZeroCall
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetMachineCall
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidOriginalBoundZero
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidOriginalConditionalBounds
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidOriginalJetCodec
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalCodec
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZeroControl
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZeroMachine
public import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZeroProtocol
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PathSpace
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PathTransport
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.PeriodApproximation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PeriodicExtension
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PeriodicIntegral
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PeriodicReferenceWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseAngles
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseChartUniqueness
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseExponentialWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseLogPrimitive
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseLogProgram
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhaseLoopObstruction
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhasePositiveWord
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.PhaseSamples
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.PhysicalH1Energy
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhysicalLine
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PhysicalPoissonAddress
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PhysicalPoissonGauge
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PhysicalPoissonPhaseValueError
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PhysicalReferenceValue
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonBetaExecution
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonBounds
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonCoefficient
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonEffective
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonEquation
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonFiniteValueError
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonPreparedValueError
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonRegularity
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonTermError
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonThirdBound
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonTruncation
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonValueBudget
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.PoissonValueExecution
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.PreparedSourceGauge
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.QuaternionH1Energy
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ReferenceAngle
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ReferenceBranches
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.ReferenceMeanLiftInvariant
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ReferenceRescaling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ReferenceSeedPalette
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ReferenceValue
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.RelativeTransport
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.RescaledLine
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ScalarWordProduct
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SeedApproximation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SeedChart
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SeedChartTransfer
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SeedPaletteExecution
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SeedSqrt
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SeedTransferBudget
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.SeedTransferredH1
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.SeedTransferredProducer
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SeededConnectionGrid
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SeededGaugeGrid
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SeededPhysical
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Seeds
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SmoothSeedAtlas
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SmoothStepProgram
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceAngularIdentity
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceAngularWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCoefficientCube
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCoefficientFromGap
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCoefficientGrid
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCoefficientWord
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceConnectionSampling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCorrectedIdentity
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCorrectionWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceCurvature
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceFourierCoefficient
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceFrameBounds
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.SourceGaugeArtifactH1
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.SourceGaugeFourierArtifact
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceGaugePhysicalValue
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceJetCurvature
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceJetExecution
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceJets
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanBound
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanBounds
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanError
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanExecution
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanPhysical
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanPlan
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanSector
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.SourceMeanSum
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceMoment
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourcePath
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourcePhaseLog
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourcePhasePrimitive
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourcePhaseWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceRegularity
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceRescaling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceTransportWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SourceWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SpatialLipschitz
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SpatialNormLipschitz
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SpinCoefficient
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SpinRepresentation
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.StoredGaugeArtifact
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.StoredGaugeArtifactH1
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.StoredGaugeState
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.StoredGaugeUnitSampling
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.StoredPoissonPreparation
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.StoredReferenceFrame
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.SupportGeometry
public import Qatlib.Concepts.EffectiveGauge.RationalFlow.TerminalCircleSamples
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TerminalPhase
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TerminalRegularity
public import Qatlib.Concepts.EffectiveGauge.SpectralH1.TransferredGaugeArtifact
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Transport
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TransportMajorant
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TransportWordBound
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TransverseInitial
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.TransverseTransportBound
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.UnitComplexIntegral
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.UnitFourierDerivativeParseval
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.UnitFourierLinear
public import Qatlib.Concepts.EffectiveGauge.TorusFourier.UnitFourierParseval
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.UnitSourceMoment
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.UnitSourceWord
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.UnitTorusDescent
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordAffine
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordAngular
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordConnection
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordCubeClosure
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordIntegral
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordPeriodic
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordPrimitive
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordProduct
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.WordTransport
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ZeroReference
public import Qatlib.Concepts.EffectiveGauge.HopfAtlas.ZeroSource

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.ClebschFourier

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyCube_card`, retaining every input and premise. -/
theorem contract_frequencyCube_card (n : ℕ) : #(Finset.Icc (-n : SpatialFrequency) n)=(2*n+1)^3 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyCube_card n

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyShell_card`, retaining every input and premise. -/
theorem contract_frequencyShell_card (n : ℕ) (hn : 0<n) : #(Finset.box n : Finset SpatialFrequency)=24*n^2+2 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyShell_card n hn

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.summable_frequencyRadius_rpow`, retaining every input and premise. -/
theorem contract_summable_frequencyRadius_rpow (r : ℝ) (hr : r < -3) :
    Summable (fun k : SpatialFrequency => (frequencyRadius k : ℝ)^r) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.summable_frequencyRadius_rpow r hr

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.tsum_frequencyRadius_rpow_le`, retaining every input and premise. -/
theorem contract_tsum_frequencyRadius_rpow_le (q : ℕ) (hq : 4≤q) :
    (∑' k : SpatialFrequency, (frequencyRadius k : ℝ)^(-(q : ℝ))) ≤ 52 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.tsum_frequencyRadius_rpow_le q hq

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped ContDiff
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitFourierMode_eq_mFourier`, retaining every input and premise. -/
theorem contract_unitFourierMode_eq_mFourier (k : SpatialFrequency) (x : SpatialPoint) :
    unitFourierMode k x=UnitAddTorus.mFourier k (fun j => (x j : UnitAddCircle)) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitFourierMode_eq_mFourier k x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitFourierCoefficient_partial`, retaining every input and premise. -/
theorem contract_unitFourierCoefficient_partial (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : IsUnitPeriodicField f) (k : SpatialFrequency) (i : Fin 3) :
    unitFourierCoefficient (spatialWordPartial f [i])
      (contDiff_spatialWordPartial f hf [i]).continuous
      (unitPeriodicField_spatialWordPartial f hf hp [i]) k=
      ((physicalPeriod : ℂ)*Complex.I*(k i : ℂ))*unitFourierCoefficient f hf.continuous hp k := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitFourierCoefficient_partial f hf hp k i

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitFourier_hasSum`, retaining every input and premise. -/
theorem contract_unitFourier_hasSum (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : IsUnitPeriodicField f) (M : ℝ)
    (hb : ∀ i x, InUnitCube x → ‖spatialWordPartial f (List.replicate 6 i) x‖ ≤ M)
    (x : SpatialPoint) :
    HasSum (fun k : SpatialFrequency => unitFourierMode k x*unitFourierCoefficient f hf.continuous hp k) (f x) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitFourier_hasSum f hf hp M hb x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitPoissonCoefficient_laplacian`, retaining every input and premise. -/
theorem contract_unitPoissonCoefficient_laplacian (a : Fin 3 → SpatialFrequency → ℂ)
    (k : SpatialFrequency) :
    -((physicalPeriod : ℂ)^2*(frequencyEnergy k : ℂ))*unitPoissonCoefficient a k=
      -∑ j : Fin 3, ((physicalPeriod : ℂ)*Complex.I*(k j : ℂ))*a j k := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitPoissonCoefficient_laplacian a k

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitPoissonCoefficient_sixthOrder_decay`, retaining every input and premise. -/
theorem contract_unitPoissonCoefficient_sixthOrder_decay (f : Fin 3 → SpatialPoint → ℂ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : ∀ j, IsUnitPeriodicField (f j)) (M : ℝ)
    (hb : ∀ j i x, InUnitCube x → ‖spatialWordPartial (f j) (List.replicate 6 i) x‖ ≤ M)
    (k : SpatialFrequency) (hk : k≠0) :
    ‖unitPoissonCoefficient (fun j => unitFourierCoefficient (f j) (hf j).continuous (hp j)) k‖ ≤
      3*M/(physicalPeriod^7*(frequencyRadius k : ℝ)^7) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitPoissonCoefficient_sixthOrder_decay f hf hp M hb k hk

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitRealPoisson_truncation_bound`, retaining every input and premise. -/
theorem contract_unitRealPoisson_truncation_bound (f : Fin 3 → SpatialPoint → ℂ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : ∀ j, IsUnitPeriodicField (f j)) (M : ℝ)
    (hb : ∀ j i x, InUnitCube x → ‖spatialWordPartial (f j) (List.replicate 6 i) x‖ ≤ M)
    (N : ℕ) (hN : 0<N) (x : SpatialPoint) :
    let a := unitPoissonCoefficient (fun j => unitFourierCoefficient (f j) (hf j).continuous (hp j))
    ‖unitRealPoisson f hf hp x-Complex.reCLM (unitFourierTruncation a N x)‖ ≤
      156*M/(N : ℝ)^3 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitRealPoisson_truncation_bound f hf hp M hb N hN x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitRealPoisson_truncation_cutoff`, retaining every input and premise. -/
theorem contract_unitRealPoisson_truncation_cutoff (f : Fin 3 → SpatialPoint → ℂ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : ∀ j, IsUnitPeriodicField (f j)) (M : ℝ)
    (hb : ∀ j i x, InUnitCube x → ‖spatialWordPartial (f j) (List.replicate 6 i) x‖ ≤ M)
    (N : ℕ) (hN : 0<N) (tolerance : ℝ)
    (hbudget : 400*M ≤ tolerance*(N : ℝ)^3) (x : SpatialPoint) :
    let a := unitPoissonCoefficient (fun j => unitFourierCoefficient (f j) (hf j).continuous (hp j))
    ‖unitRealPoisson f hf hp x-Complex.reCLM (unitFourierTruncation a N x)‖ ≤ tolerance/2 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitRealPoisson_truncation_cutoff f hf hp M hb N hN tolerance hbudget x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitClosed_divFree_constant`, retaining every input and premise. -/
theorem contract_unitClosed_divFree_constant (f : Fin 3 → SpatialPoint → ℂ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : ∀ j, IsUnitPeriodicField (f j))
    (hc : ∀ x i j, spatialWordPartial (f j) [i] x=spatialWordPartial (f i) [j] x)
    (hd : ∀ x, (∑ j : Fin 3, spatialWordPartial (f j) [j] x)=0) (j : Fin 3) (x : SpatialPoint) :
    f j x=unitFourierCoefficient (f j) (hf j).continuous (hp j) 0 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.unitClosed_divFree_constant f hf hp hc hd j x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.physicalClosed_divFree_constant`, retaining every input and premise. -/
theorem contract_physicalClosed_divFree_constant (f : Fin 3 → SpatialPoint → ℝ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hp : ∀ j, IsPeriodicField (f j))
    (hc : ∀ x i j, spatialWordPartial (f j) [i] x=spatialWordPartial (f i) [j] x)
    (hd : ∀ x, (∑ j : Fin 3, spatialWordPartial (f j) [j] x)=0) (j : Fin 3) (x : SpatialPoint) :
    f j x=f j 0 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.physicalClosed_divFree_constant f hf hp hc hd j x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset
open scoped Topology

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.tsum_nat_rpow_neg_two_le_two`, retaining every input and premise. -/
theorem contract_tsum_nat_rpow_neg_two_le_two : (∑' n : ℕ, (n : ℝ)^(-2 : ℝ)) ≤ 2 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.tsum_nat_rpow_neg_two_le_two

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyRadius_le_iff`, retaining every input and premise. -/
theorem contract_frequencyRadius_le_iff (k : SpatialFrequency) (n : ℕ) :
    frequencyRadius k ≤ n ↔ ∀ i, (k i).natAbs ≤ n := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyRadius_le_iff k n

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyRadius_eq_zero_iff`, retaining every input and premise. -/
theorem contract_frequencyRadius_eq_zero_iff (k : SpatialFrequency) : frequencyRadius k=0 ↔ k=0 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyRadius_eq_zero_iff k

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyRadius_pos`, retaining every input and premise. -/
theorem contract_frequencyRadius_pos (k : SpatialFrequency) (hk : k≠0) : 0<frequencyRadius k := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyRadius_pos k hk

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyRadius_attained`, retaining every input and premise. -/
theorem contract_frequencyRadius_attained (k : SpatialFrequency) : ∃ i, (k i).natAbs=frequencyRadius k := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyRadius_attained k

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequency_mem_cube`, retaining every input and premise. -/
theorem contract_frequency_mem_cube (k : SpatialFrequency) (n : ℕ) :
    k ∈ Finset.Icc (-n : SpatialFrequency) n ↔ frequencyRadius k ≤ n := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequency_mem_cube k n

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequency_mem_shell`, retaining every input and premise. -/
theorem contract_frequency_mem_shell (k : SpatialFrequency) (n : ℕ) :
    k ∈ Finset.box n ↔ frequencyRadius k=n := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequency_mem_shell k n

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyShell_card_succ`, retaining every input and premise. -/
theorem contract_frequencyShell_card_succ (n : ℕ) : #(Finset.box (n+1) : Finset SpatialFrequency)=24*(n+1)^2+2 := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyShell_card_succ n

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Finset

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.frequencyShell_partition`, retaining every input and premise. -/
theorem contract_frequencyShell_partition (k : SpatialFrequency) : ∃! n, k ∈ Finset.box n := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.frequencyShell_partition k

end

end QatlibTests.ClebschFourier
