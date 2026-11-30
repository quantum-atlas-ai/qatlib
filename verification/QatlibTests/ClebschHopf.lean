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
namespace QatlibTests.ClebschHopf

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion RealInnerProductSpace ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.connectionValue_iPlane_mul`, retaining every input and premise. -/
theorem contract_connectionValue_iPlane_mul (z dz q dq : ℍ) (hj : z.imJ=0) (hk : z.imK=0) :
    connectionValue (z*q) (dz*q+z*dq)=
      Quaternion.normSq z*connectionValue q dq+Quaternion.normSq q*connectionValue z dz := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.connectionValue_iPlane_mul z dz q dq hj hk

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion RealInnerProductSpace ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.connection_gauge`, retaining every input and premise. -/
theorem contract_connection_gauge {q : QuaternionField} {theta : SpatialPoint → ℝ} {x : SpatialPoint}
    (hq : DifferentiableAt ℝ q x) (ht : DifferentiableAt ℝ theta x) (j : Fin 3) :
    connection (fun y => phase (theta y)*q y) x j =
      connection q x j+(fderiv ℝ theta x (EuclideanSpace.single j 1))*Quaternion.normSq (q x) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.connection_gauge hq ht j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion RealInnerProductSpace ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.connection_gauge_unit`, retaining every input and premise. -/
theorem contract_connection_gauge_unit {q : QuaternionField} {theta : SpatialPoint → ℝ} {x : SpatialPoint}
    (hq : DifferentiableAt ℝ q x) (ht : DifferentiableAt ℝ theta x) (hu : ‖q x‖ = 1)
    (j : Fin 3) :
    connection (fun y => phase (theta y)*q y) x j =
      connection q x j+fderiv ℝ theta x (EuclideanSpace.single j 1) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.connection_gauge_unit hq ht hu j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion RealInnerProductSpace ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.sameHopf_ratio_partial`, retaining every input and premise. -/
theorem contract_sameHopf_ratio_partial (q r : QuaternionField) (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (huq : ∀ y, ‖q y‖=1) (hur : ∀ y, ‖r y‖=1)
    (hh : ∀ y, hopf (r y)=hopf (q y)) (x : SpatialPoint) (j : Fin 3) :
    spatialPartial (fun y => r y*star (q y)) x j=
      (connection r x j-connection q x j) • (iAxis*(r x*star (q x))) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.sameHopf_ratio_partial q r hq hr huq hur hh x j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.sameSource_solenoidal_classification`, retaining every input and premise. -/
theorem contract_sameSource_solenoidal_classification
    (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q r : QuaternionField) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (huq : ∀ x, ‖q x‖=1) (hur : ∀ x, ‖r x‖=1)
    (hpq : IsPeriodicField q) (hpr : IsPeriodicField r)
    (hhq : ∀ x, hopf (q x)=spinOfVector (v x))
    (hhr : ∀ x, hopf (r x)=spinOfVector (v x))
    (hsq : IsSolenoidal q) (hsr : IsSolenoidal r) :
    ∃ n : SpatialFrequency,
      (∀ x j, connection r x j=connection q x j+(n j : ℝ)) ∧
      (∀ x, r x=phase (windingLinear n x)*(r 0*star (q 0))*q x) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.sameSource_solenoidal_classification v hv q r hq hr huq hur hpq hpr hhq hhr hsq hsr

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.sameSource_solenoidal_eq_of_mean_cell_origin`, retaining every input and premise. -/
theorem contract_sameSource_solenoidal_eq_of_mean_cell_origin
    (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q r : QuaternionField) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (huq : ∀ x, ‖q x‖=1) (hur : ∀ x, ‖r x‖=1)
    (hpq : IsPeriodicField q) (hpr : IsPeriodicField r)
    (hhq : ∀ x, hopf (q x)=spinOfVector (v x))
    (hhr : ∀ x, hopf (r x)=spinOfVector (v x))
    (hsq : IsSolenoidal q) (hsr : IsSolenoidal r) (shift : Fin 3 → ℝ)
    (hmq : ∀ j, shift j+1/8<physicalCubeMean (fun x => connection q x j) ∧
      physicalCubeMean (fun x => connection q x j)<shift j+7/8)
    (hmr : ∀ j, shift j+1/8<physicalCubeMean (fun x => connection r x j) ∧
      physicalCubeMean (fun x => connection r x j)<shift j+7/8)
    (h0 : r 0=q 0) : r=q := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.sameSource_solenoidal_eq_of_mean_cell_origin v hv q r hq hr huq hur hpq hpr hhq hhr hsq hsr shift hmq hmr h0

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Set
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.no_continuous_global_hopf_section`, retaining every input and premise. -/
theorem contract_no_continuous_global_hopf_section (sigma : UnitHopfSpin → ℍ) (hs : Continuous sigma)
    (hn : ∀ s, ‖sigma s‖=1) (hh : ∀ s, hopf (sigma s)=s.val) : False := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.no_continuous_global_hopf_section sigma hs hn hh

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.northSeed_contDiffOn`, retaining every input and premise. -/
theorem contract_northSeed_contDiffOn : ContDiffOn ℝ ∞ northSeed (seedChartDomain .north) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.northSeed_contDiffOn

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.southSeed_contDiffOn`, retaining every input and premise. -/
theorem contract_southSeed_contDiffOn : ContDiffOn ℝ ∞ southSeed (seedChartDomain .south) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.southSeed_contDiffOn

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.SpectralH1 Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set
open scoped Quaternion ContDiff

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.seedChartTransition_contDiffOn`, retaining every input and premise. -/
theorem contract_seedChartTransition_contDiffOn (a b : SeedChart) :
    ContDiffOn ℝ ∞ (seedChartTransition a b) (seedChartDomain a∩seedChartDomain b) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.seedChartTransition_contDiffOn a b

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.rationalSeedTransitionRun_correct`, retaining every input and premise. -/
theorem contract_rationalSeedTransitionRun_correct (v : SpatialPoint → SpatialPoint) (hu : ∀ x, ‖v x‖=1)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source)
    (m1 m2 : ℚ) (a b : SeedChart)
    (ha : seedChartAccepted (originSpinSamples (rescaledSpinSamples source m1 m2) 4) a=true)
    (hb : seedChartAccepted (originSpinSamples (rescaledSpinSamples source m1 m2) 4) b=true)
    (tolerance : ℚ) (ht : 0<tolerance) :
    ∃ value, rationalSeedTransitionRun source m1 m2 a b tolerance=some value ∧
      ‖rationalQuaternionCast value-seedChartTransition a b (sourceQuaternion v 0)‖ ≤ (tolerance : ℝ)/2 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.rationalSeedTransitionRun_correct v hu source hs m1 m2 a b ha hb tolerance ht

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow
open scoped Quaternion ContDiff
open Set

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.sourcePeriodicReference_spec`, retaining every input and premise. -/
theorem contract_sourcePeriodicReference_spec (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (hu : ∀ w, ‖v w‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source)
    (m1 m2 eta : ℚ) (he : 0<eta) (B : Set SpatialPoint)
    (hB : ∀ w ∈ B, InFundamentalCube w) (mu : ℝ) (hm : 0<mu)
    (hg : ∀ w ∈ B, ∀ a, OnCubeBoundary a → mu ≤ ‖w-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a ∉ B → b ∉ B → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) :
    IsPeriodicField (sourcePeriodicReference v hv hu source hs m1 m2 eta) ∧
      IsSmoothUnitLift (sourceQuaternion v) (sourcePeriodicReference v hv hu source hs m1 m2 eta) ∧
      sourcePeriodicReference v hv hu source hs m1 m2 eta 0=rescaledOriginSeed v source m1 m2 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.sourcePeriodicReference_spec v hv hu hp source hs m1 m2 eta he B hB mu hm hg hoff hmargin

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.windingLift_connection_period`, retaining every input and premise. -/
theorem contract_windingLift_connection_period (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1)
    (x : SpatialPoint) (j : Fin 3) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      connection (windingLift n q0) (x+t • EuclideanSpace.single j 1) j) =
        physicalPeriod*(n j : ℝ) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.windingLift_connection_period n q0 hq x j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.windingLift_velocity_period`, retaining every input and premise. -/
theorem contract_windingLift_velocity_period (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1)
    (hbar : ℝ) (x : SpatialPoint) (j : Fin 3) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      velocity hbar (windingLift n q0) (x+t • EuclideanSpace.single j 1) j) =
        physicalPeriod*(hbar*(n j : ℝ)) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.windingLift_velocity_period n q0 hq hbar x j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open scoped Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.windingLift_holonomy`, retaining every input and premise. -/
theorem contract_windingLift_holonomy (n : Fin 3 → ℤ) (q0 : ℍ) (hq : ‖q0‖=1)
    (x : SpatialPoint) (j : Fin 3) :
    phase (∫ t in (0 : ℝ)..physicalPeriod,
      connection (windingLift n q0) (x+t • EuclideanSpace.single j 1) j) = 1 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.windingLift_holonomy n q0 hq x j

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.physicalLoopIntegral_partial_periodic`, retaining every input and premise. -/
theorem contract_physicalLoopIntegral_partial_periodic (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ ∞ f) (hp : IsPeriodicField f) (j : Fin 3) (x : SpatialPoint) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      fderiv ℝ f (x+t • EuclideanSpace.single j 1) (EuclideanSpace.single j 1))=0 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.physicalLoopIntegral_partial_periodic f hf hp j x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.poissonCorrectedLift_connection_period`, retaining every input and premise. -/
theorem contract_poissonCorrectedLift_connection_period (q : QuaternionField) (hq : ContDiff ℝ ∞ q)
    (hp : IsPeriodicField q) (hu : ∀ x, ‖q x‖=1) (j : Fin 3) (x : SpatialPoint) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      connection (poissonCorrectedLift q hq hp) (x+t • EuclideanSpace.single j 1) j)=
      ∫ t in (0 : ℝ)..physicalPeriod, connection q (x+t • EuclideanSpace.single j 1) j := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.poissonCorrectedLift_connection_period q hq hp hu j x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.selectedPoissonGauge_connection_period`, retaining every input and premise. -/
theorem contract_selectedPoissonGauge_connection_period (q : QuaternionField) (hq : ContDiff ℝ ∞ q)
    (hp : IsPeriodicField q) (hu : ∀ x, ‖q x‖=1) (result : SourceMeanSectorResult)
    (j : Fin 3) (x : SpatialPoint) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      connection (selectedPoissonGauge q hq hp result) (x+t • EuclideanSpace.single j 1) j)=
      (∫ t in (0 : ℝ)..physicalPeriod, connection q (x+t • EuclideanSpace.single j 1) j)+
        physicalPeriod*((result.choices j).winding : ℝ) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.selectedPoissonGauge_connection_period q hq hp hu result j x

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.coordinateEdge_on_boundary`, retaining every input and premise. -/
theorem contract_coordinateEdge_on_boundary (j : Fin 3) (t : ℝ) (ht : t∈Icc 0 physicalPeriod) :
    OnCubeBoundary (t • EuclideanSpace.single j 1) := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.coordinateEdge_on_boundary j t ht

end

section
open Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.TorusFourier
open Set MeasureTheory
open scoped ContDiff Quaternion

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.sourcePeriodicReference_connection_period`, retaining every input and premise. -/
theorem contract_sourcePeriodicReference_connection_period (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖=1) (hp : IsPeriodicField v)
    (source : (Fin 3 → ℚ) × ℕ → RationalSpinSample) (hs : OriginalSpinSourceAccurate v source)
    (m1 m2 eta : ℚ) (he : 0<eta) (B : Set SpatialPoint)
    (hB : ∀ x ∈ B, InFundamentalCube x) (mu : ℝ) (hm : 0<mu)
    (hg : ∀ x ∈ B, ∀ a, OnCubeBoundary a → mu ≤ ‖x-a‖)
    (hoff : ∀ a b, InFundamentalCube a → InFundamentalCube b → a ∉ B → b ∉ B → v a=v b)
    (hmargin : 7*(eta : ℝ) ≤ mu/2) (j : Fin 3) :
    (∫ t in (0 : ℝ)..physicalPeriod,
      connection (sourcePeriodicReference v hv hu source hs m1 m2 eta)
        (t • EuclideanSpace.single j 1) j)=0 := by
  exact Qatlib.Concepts.EffectiveGauge.HopfAtlas.sourcePeriodicReference_connection_period v hv hu hp source hs m1 m2 eta he B hB mu hm hg hoff hmargin j

end

end QatlibTests.ClebschHopf
