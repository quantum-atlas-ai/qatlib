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
namespace QatlibTests.ClebschMachine

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.RawMachine
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidRationalBridge.read_complete`, retaining every input and premise. -/
theorem contract_PaidRationalBridge_read_complete (q : RedundantRational.Frac) (tail : CanonicalCodec.Bits) :
    read (encode q++tail)=some (q,tail) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read_complete q tail

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.RawMachine
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidRationalBridge.read_sound`, retaining every input and premise. -/
theorem contract_PaidRationalBridge_read_sound (input : CanonicalCodec.Bits) (q : RedundantRational.Frac) (tail : CanonicalCodec.Bits)
    (h : read input=some (q,tail)) : input=encode q++tail := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read_sound input q tail h

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.RawMachine
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidRationalBridge.read_eq_some_iff`, retaining every input and premise. -/
theorem contract_PaidRationalBridge_read_eq_some_iff (input : CanonicalCodec.Bits) (q : RedundantRational.Frac)
    (tail : CanonicalCodec.Bits) : read input=some (q,tail) ↔ input=encode q++tail := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.read_eq_some_iff input q tail

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Turing
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidRationalZero.raw_machine`, retaining every input and premise. -/
theorem contract_PaidRationalZero_raw_machine :
    ∃ (states coef : ℕ) (machine : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))), 0<coef ∧
      ∀ q : RedundantRational.Frac,
        CanonicalCodec.Runs machine (PaidRationalBridge.encode q) [decide (q.num.1=q.num.2)]
          (coef*(1+(PaidRationalBridge.encode q).length)^2)
          (coef*(1+(PaidRationalBridge.encode q).length)^2) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalZero.raw_machine

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Turing
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidBoundCompression.Fields.raw_fields`, retaining every input and premise. -/
theorem contract_PaidBoundCompression_Fields_raw_fields (q : RedundantRational.Frac) :
    Stacks.Execution program (TM2.init Slot.raw (PaidRationalBridge.encode q).reverse)
      ⟨none,default,state (operands q.num.1.bits q.num.2.bits q.den.1.bits q.den.2.bits) [] [] []⟩
      (3000*(1+(PaidRationalBridge.encode q).length)^2) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.raw_fields q

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Turing
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidBoundBank.bank_machine_quadratic`, retaining every input and premise. -/
theorem contract_PaidBoundBank_bank_machine_quadratic {states : ℕ}
    (machine : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ∃ (compiledStates : ℕ) (compiled : TM0.Machine CanonicalCodec.TM.Symbol (Fin (compiledStates+1)))
      (coef : ℕ), 0<coef ∧
      ∀ (replies : Fin 9 → CanonicalCodec.Bits) (time space : Fin 9 → ℕ) (B : ℕ),
        (∀ i, CanonicalCodec.Runs machine (queryBits i) (replies i) (time i) (space i)) →
        (∀ i,(replies i).length≤B) → (∀ i,time i≤B) →
        CanonicalCodec.Runs compiled [] (bankOutput replies)
          (coef*(1+B)^2) (coef*(1+B)^2) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundBank.bank_machine_quadratic machine

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Turing
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidConditionalBoundBank.bank_machine_quadratic`, retaining every input and premise. -/
theorem contract_PaidConditionalBoundBank_bank_machine_quadratic {states : ℕ}
    (machine : TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) :
    ∃ (compiledStates : ℕ) (compiled : TM0.Machine CanonicalCodec.TM.Symbol (Fin (compiledStates+1)))
      (coef : ℕ), 0<coef ∧
      ∀ (answers : Fin 9 → RedundantRational.Frac) (time space : Fin 9 → ℕ) (B : ℕ),
        let replies := fun i => PaidRationalBridge.encode (answers i)
        let flag := decide ((answers 0).num.1=(answers 0).num.2)
        let stop : Fin 9 := if flag then 0 else 8
        (∀ i,i.val≤stop.val → CanonicalCodec.Runs machine (PaidBoundBank.queryBits i) (replies i) (time i) (space i)) →
        (∀ i,i.val≤stop.val → (replies i).length≤B) → (∀ i,i.val≤stop.val → time i≤B) →
        CanonicalCodec.Runs compiled [] (bankOutput replies stop flag) (coef*(1+B)^2) (coef*(1+B)^2) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidConditionalBoundBank.bank_machine_quadratic machine

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Turing
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidBoundCompression.Threshold.prepared_execution_raw_length`, retaining every input and premise. -/
theorem contract_PaidBoundCompression_Threshold_prepared_execution_raw_length (q : RedundantRational.Frac) (j : ℕ) :
    Stacks.Execution program
      ⟨some default,default,state (preparedInputs q j) (fun _ => []) [] (fun _ => [])⟩
      ⟨none,default,Function.update (fun _ => []) Slot.output [enoughBit q j]⟩
      (500000*(39+(PaidRationalBridge.encode q).length+2*(CanonicalCodec.natBits j).length)^3) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.prepared_execution_raw_length q j

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidJetProtocol.source_call`, retaining every input and premise. -/
theorem contract_PaidJetProtocol_source_call {states : ℕ}
    (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1)))
    (query : Query) (reply : Reply) (time space : ℕ)
    (hrun : CanonicalCodec.Runs machine (encodeQuery query) (encodeReply reply) time space) :
    ∃ steps,
      CanonicalCodec.TM.Stacks.stackRun (RawCall.program machine) steps (RawCall.initial (encodeQuery query))=
        some ⟨none,default,Function.update (fun _ => []) RawCall.outputSlot (encodeReply reply).reverse⟩ ∧
      CanonicalCodec.TM.Stacks.stackRunClock (RawCall.program machine) steps (RawCall.initial (encodeQuery query)) ≤
        10050*(1+(encodeQuery query).length+time)^2 ∧
      readReply (encodeReply reply)=some (reply,[]) := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.source_call machine query reply time space hrun

end

section
open Qatlib.Concepts.EffectiveGauge.CodedFloor Qatlib.Concepts.EffectiveGauge.HopfAtlas Qatlib.Concepts.EffectiveGauge.RationalFlow Qatlib.Concepts.EffectiveGauge.RawMachine
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport
open Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol

/-- Complete fixed-source contract `QuantumAlgorithm.OpenQuestions.ClebschComputableGauge.PaidJetProtocol.source_call_accurate`, retaining every input and premise. -/
theorem contract_PaidJetProtocol_source_call_accurate (v : SpatialPoint → SpatialPoint) {states : ℕ}
    (machine : Turing.TM0.Machine CanonicalCodec.TM.Symbol (Fin (states+1))) (hs : MachineAccurate v machine)
    (X : Fin 3 → ℚ) (alpha : Fin 3 → ℕ) (b : ℕ)
    (hX : ∀ i, 0 ≤ (X i : ℝ) ∧ (X i : ℝ) ≤ physicalPeriod) :
    ∃ (reply : Reply) (time space steps : ℕ),
      CanonicalCodec.Runs machine (encodeQuery (queryOfOriginal ((X,alpha),b))) (encodeReply reply) time space ∧
      CanonicalCodec.TM.Stacks.stackRun (RawCall.program machine) steps
          (RawCall.initial (encodeQuery (queryOfOriginal ((X,alpha),b))))=
        some ⟨none,default,Function.update (fun _ => []) RawCall.outputSlot (encodeReply reply).reverse⟩ ∧
      CanonicalCodec.TM.Stacks.stackRunClock (RawCall.program machine) steps
          (RawCall.initial (encodeQuery (queryOfOriginal ((X,alpha),b)))) ≤
        10050*(1+(encodeQuery (queryOfOriginal ((X,alpha),b))).length+time)^2 ∧
      readReply (encodeReply reply)=some (reply,[]) ∧
      ∀ j, |(replyValue reply j : ℝ)-spatialWordPartial v
        (List.replicate (alpha 0) 0++List.replicate (alpha 1) 1++List.replicate (alpha 2) 2)
        (rationalSpatialPoint X) j| ≤ (2^b : ℝ)⁻¹ := by
  exact Qatlib.Concepts.EffectiveGauge.RawMachine.PaidJetProtocol.source_call_accurate v machine hs X alpha b hX

end

end QatlibTests.ClebschMachine
