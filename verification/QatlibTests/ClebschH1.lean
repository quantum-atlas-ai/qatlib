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
namespace QatlibTests.ClebschH1

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.physicalFieldH1Energy_scale`, retaining every input and premise. -/
theorem contract_physicalFieldH1Energy_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpatialPoint → E) (hf : ContDiff ℝ ∞ f) :
    physicalFieldH1Energy f=physicalPeriod^3*unitFieldH1Energy (fun u => f (physicalPeriod • u)) := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.physicalFieldH1Energy_scale f hf

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open MeasureTheory Set
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitFourierResidual_parseval`, retaining every input and premise. -/
theorem contract_unitFourierResidual_parseval (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : IsUnitPeriodicField f) (a : SpatialFrequency → ℂ) (N : ℕ) :
    HasSum (fun k : SpatialFrequency =>
      ‖unitFourierCoefficient f hf.continuous hp k-(if k∈Finset.Icc (-N : SpatialFrequency) N then a k else 0)‖^2)
      (∫ u : Fin 3 → ℝ in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1),
        ‖unitFourierResidual f a N (WithLp.toLp 2 u)‖^2) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitFourierResidual_parseval f hf hp a N

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open MeasureTheory Set
open scoped ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.unitFourierResidual_partial_parseval`, retaining every input and premise. -/
theorem contract_unitFourierResidual_partial_parseval (f : SpatialPoint → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : IsUnitPeriodicField f) (a : SpatialFrequency → ℂ) (N : ℕ) (i : Fin 3) :
    HasSum (fun k : SpatialFrequency => physicalPeriod^2*(k i : ℝ)^2*
      ‖unitFourierCoefficient f hf.continuous hp k-(if k∈Finset.Icc (-N : SpatialFrequency) N then a k else 0)‖^2)
      (∫ u : Fin 3 → ℝ in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1),
        ‖spatialWordPartial (unitFourierResidual f a N) [i] (WithLp.toLp 2 u)‖^2) := by
  exact Qatlib.Concepts.EffectiveGauge.TorusFourier.unitFourierResidual_partial_parseval f hf hp a N i

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.gaugeArtifact_normalized_H1_bound`, retaining every input and premise. -/
theorem contract_gaugeArtifact_normalized_H1_bound (G : QuaternionField) (hG : ContDiff ℝ ∞ G)
    (hp : IsUnitPeriodicField G) (artifact : RationalGaugeFourierArtifact)
    (N M : ℕ) (length d : ℚ) (data : RationalGaugeGridData)
    (hrows : artifact.coefficients=(sourceFrequencyGrid N).map (fun k =>
      (Vector.ofFn k,Vector.ofFn (rationalGaugeFourierCoefficientsOfData M length k d data))))
    (delta M3 : ℝ) (hd : 0 ≤ delta) (hM : 0 ≤ M3)
    (hcoef : ∀ j : Fin 4,
      let f := fun u => quaternionComplexCoordinateCLM j (G u)
      let hf := (quaternionComplexCoordinateCLM j).contDiff.comp hG
      let hp' : IsUnitPeriodicField f := fun u n => by dsimp only [f]; rw [hp u n]
      ∀ k∈Finset.Icc (-N : SpatialFrequency) N,
        ‖unitFourierCoefficient f hf.continuous hp' k-rationalCircleCast
          (rationalGaugeFourierCoefficientsOfData M length k d data j)‖ ≤ delta)
    (hthird : ∀ i u, ‖spatialWordPartial G [i,i,i] u‖ ≤ M3) :
    unitFieldH1Energy (fun u => G u-gaugeFourierArtifactField artifact (physicalPeriod • u)) ≤
      4*(((2*N+1)^3 : ℕ)*(1+3*(N : ℝ)^2)*delta^2+
        12*M3^2/(physicalPeriod^6*((N : ℝ)+1)^4)) := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.gaugeArtifact_normalized_H1_bound G hG hp artifact N M length d data hrows delta M3 hd hM hcoef hthird

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.gaugeArtifact_physical_H1_bound`, retaining every input and premise. -/
theorem contract_gaugeArtifact_physical_H1_bound (Q : QuaternionField) (hQ : ContDiff ℝ ∞ Q)
    (hp : IsPeriodicField Q) (artifact : RationalGaugeFourierArtifact)
    (N M : ℕ) (length d : ℚ) (data : RationalGaugeGridData)
    (hrows : artifact.coefficients=(sourceFrequencyGrid N).map (fun k =>
      (Vector.ofFn k,Vector.ofFn (rationalGaugeFourierCoefficientsOfData M length k d data))))
    (delta M3 : ℝ) (hd : 0 ≤ delta) (hM : 0 ≤ M3)
    (hcoef : ∀ j : Fin 4,
      let G := fun u => Q (physicalPeriod • u)
      let f := fun u => quaternionComplexCoordinateCLM j (G u)
      let hf := (quaternionComplexCoordinateCLM j).contDiff.comp (hQ.comp (contDiff_id.const_smul physicalPeriod))
      let hp' : IsUnitPeriodicField f := fun u n => by
        exact congrArg (quaternionComplexCoordinateCLM j) (periodicField_rescale_unit Q hp u n)
      ∀ k∈Finset.Icc (-N : SpatialFrequency) N,
        ‖unitFourierCoefficient f hf.continuous hp' k-rationalCircleCast
          (rationalGaugeFourierCoefficientsOfData M length k d data j)‖ ≤ delta)
    (hthird : ∀ i u, ‖spatialWordPartial (fun u => Q (physicalPeriod • u)) [i,i,i] u‖ ≤ M3) :
    physicalFieldH1Energy (fun X => Q X-gaugeFourierArtifactField artifact X) ≤
      4*343*(((2*N+1)^3 : ℕ) : ℝ)*(1+3*(N : ℝ)^2)*delta^2+
        48*M3^2/((N : ℝ)+1)^4 := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.gaugeArtifact_physical_H1_bound Q hQ hp artifact N M length d data hrows delta M3 hd hM hcoef hthird

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.gaugeFourierArtifactValue_error`, retaining every input and premise. -/
theorem contract_gaugeFourierArtifactValue_error (artifact : RationalGaugeFourierArtifact)
    (X : Fin 3 → ℚ) (accuracy : ℚ) (ha : 0<accuracy) :
    ‖rationalQuaternionCast (gaugeFourierArtifactValue artifact X accuracy)-
      gaugeFourierArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.gaugeFourierArtifactValue_error artifact X accuracy ha

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.materializeGaugeFourierArtifactFromGap_H1_correct`, retaining every input and premise. -/
theorem contract_materializeGaugeFourierArtifactFromGap_H1_correct (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalAllJetAccurate v source)
    (bounds : ℕ → ℚ) (hb : OriginalPositiveJetBounds v bounds)
    (prepared : CachedMeanPreparation) (hrun : cachedMeanPreparationRun source bounds=some prepared)
    (gap : ℚ) (hgap : 0<gap) (B : Set SpatialPoint)
    (hB : ∀ z∈B, InFundamentalCube z)
    (hg : ∀ z∈B, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖z-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a∉B → b∉B → v a=v b)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ artifact, materializeGaugeFourierArtifactFromGap source prepared gap tolerance=some artifact ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (OriginalFirstJetAccurate.legacy v source (OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 B hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      physicalFieldH1Energy (fun X => Q X-gaugeFourierArtifactField artifact X) ≤ (tolerance : ℝ)^2/4 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (gaugeFourierArtifactValue artifact X accuracy)-
          gaugeFourierArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.materializeGaugeFourierArtifactFromGap_H1_correct v hv hu hp source hs bounds hb prepared hrun gap hgap B hB hg hoff tolerance ht

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.physicalFieldH1Energy_transfer_error`, retaining every input and premise. -/
theorem contract_physicalFieldH1Energy_transfer_error (A C : ℍ) (F Q : QuaternionField)
    (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q) :
    physicalFieldH1Energy (fun X => A*F X-C*Q X) ≤
      2*‖A‖^2*physicalFieldH1Energy (fun X => F X-Q X)+
      2*‖A-C‖^2*physicalFieldH1Energy Q := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.physicalFieldH1Energy_transfer_error A C F Q hF hQ

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.materializeSeedTransferredArtifact_H1_correct`, retaining every input and premise. -/
theorem contract_materializeSeedTransferredArtifact_H1_correct (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalAllJetAccurate v source)
    (bounds : ℕ → ℚ) (hb : OriginalPositiveJetBounds v bounds)
    (prepared : CachedMeanPreparation) (hrun : cachedMeanPreparationRun source bounds=some prepared)
    (gap : ℚ) (hgap : 0<gap) (B : Set SpatialPoint)
    (hB : ∀ z∈B, InFundamentalCube z)
    (hg : ∀ z∈B, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖z-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a∉B → b∉B → v a=v b)
    (toChart : SeedChart)
    (hto : originalSeedChartAccepted source (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) toChart=true)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ artifact, materializeSeedTransferredArtifact source prepared gap toChart tolerance=some artifact ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (OriginalFirstJetAccurate.legacy v source (OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 B hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let C := seedChartTransition (storeReferenceFrame source prepared eta).chart toChart (sourceQuaternion v 0)
      let target := constantLeftGauge C Q
      let energy := physicalFieldH1Energy (fun X => target X-transferredGaugeArtifactField artifact X)
      energy ≤ (tolerance : ℝ)^2/4 ∧ Real.sqrt energy ≤ (tolerance : ℝ)/2 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (transferredGaugeArtifactValue artifact X accuracy)-
          transferredGaugeArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.materializeSeedTransferredArtifact_H1_correct v hv hu hp source hs bounds hb prepared hrun gap hgap B hB hg hoff toChart hto tolerance ht

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.automaticSeedTransferredArtifact_H1_correct`, retaining every input and premise. -/
theorem contract_automaticSeedTransferredArtifact_H1_correct (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalAllJetAccurate v source)
    (bounds : ℕ → ℚ) (hb : OriginalPositiveJetBounds v bounds)
    (gap : ℚ) (hgap : 0<gap) (B : Set SpatialPoint)
    (hB : ∀ z∈B, InFundamentalCube z)
    (hg : ∀ z∈B, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖z-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a∉B → b∉B → v a=v b)
    (toChart : SeedChart)
    (hto : ∀ prepared, cachedMeanPreparationRun source bounds=some prepared →
      originalSeedChartAccepted source (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) toChart=true)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ prepared artifact, cachedMeanPreparationRun source bounds=some prepared ∧
      automaticSeedTransferredArtifact source bounds gap toChart tolerance=some artifact ∧
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (OriginalFirstJetAccurate.legacy v source (OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 B hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let C := seedChartTransition (storeReferenceFrame source prepared eta).chart toChart (sourceQuaternion v 0)
      let target := constantLeftGauge C Q
      let energy := physicalFieldH1Energy (fun X => target X-transferredGaugeArtifactField artifact X)
      energy ≤ (tolerance : ℝ)^2/4 ∧ Real.sqrt energy ≤ (tolerance : ℝ)/2 ∧
      ∀ X : Fin 3 → ℚ, ∀ accuracy : ℚ, 0<accuracy →
        ‖rationalQuaternionCast (transferredGaugeArtifactValue artifact X accuracy)-
          transferredGaugeArtifactField artifact (rationalSpatialPoint X)‖ ≤ (accuracy : ℝ)/2 := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.automaticSeedTransferredArtifact_H1_correct v hv hu hp source hs bounds hb gap hgap B hB hg hoff toChart hto tolerance ht

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.seedTransferredTarget_spec`, retaining every input and premise. -/
theorem contract_seedTransferredTarget_spec (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalAllJetAccurate v source)
    (prepared : CachedMeanPreparation)
    (gap : ℚ) (hgap : 0<gap) (B : Set SpatialPoint)
    (hB : ∀ z∈B, InFundamentalCube z)
    (hg : ∀ z∈B, ∀ a, OnCubeBoundary a → (gap : ℝ) ≤ ‖z-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a∉B → b∉B → v a=v b)
    (toChart : SeedChart)
    (hto : originalSeedChartAccepted source (prepared.derivativeBounds 1) (prepared.derivativeBounds 2) toChart=true)
 :
      let eta := referenceUnitCollar gap
      let collar := referenceUnitCollar_spec gap hgap
      let margin : 7*(eta : ℝ) ≤ (gap : ℝ)/2 := by
        have h : ((7*eta : ℚ) : ℝ) ≤ ((gap/2 : ℚ) : ℝ) := Rat.cast_le.mpr collar.2.2
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] using h
      let q := preparedPeriodicReference v hv hu source hs prepared eta
      let spec := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0)
        (OriginalFirstJetAccurate.legacy v source (OriginalAllJetAccurate.first v source hs))
        (prepared.derivativeBounds 1) (prepared.derivativeBounds 2)
        eta collar.1 B hB (gap : ℝ) (Rat.cast_pos.mpr hgap) hg hoff margin
      let Q := selectedPoissonGauge q spec.2.1.1 spec.1 prepared.sector
      let C := seedChartTransition (storeReferenceFrame source prepared eta).chart toChart (sourceQuaternion v 0)
      let target := constantLeftGauge C Q
      ContDiff ℝ ∞ target ∧ (∀ X, ‖target X‖=1 ∧ hopf (target X)=sourceQuaternion v X) ∧
      IsPeriodicField target ∧ IsSolenoidal target ∧
      (∀ X j, connection target X j=connection Q X j) ∧
      target 0=exactChartSeed toChart (sourceQuaternion v 0) ∧ HasSeedChartPhase toChart (target 0) := by
  exact Qatlib.Concepts.EffectiveGauge.SpectralH1.seedTransferredTarget_spec v hv hu hp source hs prepared gap hgap B hB hg hoff toChart hto

end

end QatlibTests.ClebschH1
