/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.QuantumPCA14.FeatureReadout.CopyQpca

@[expose] public section


/-!
# Regression Consumers for Quantum PCA Readout

Concrete fixtures for the quantum PCA readout: an off-grid phase spreads over two clock branches with exact weights, the conditional state stays genuinely mixed, posterior purity needs its contamination term, and sample moments, spectral tails, and a threshold-run error bound are computed exactly.
-/
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.HspRecovery.SieveLaw Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Concepts.CopyEvolution.SelfTomography

namespace QatlibTests.Qpca
open Matrix
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

example : FullEq2 ∧ ConditionalEigenvectors ∧ IndependentLearning ∧ ImprovedPhase ∧
    PrincipalComponents ∧ ProcessLearning := qpca_evolution_eigenvectors_sampling_and_learning

def halfEigen : Fin 2 → ℝ := fun _ => 1/2
def mixed : Operator 2 := spectralState 1 halfEigen

theorem mixed_density : IsDensityOperator mixed := by
  exact spectralState_density 1 halfEigen (Submonoid.one_mem _) (by intro i; norm_num [halfEigen])
    (by norm_num [halfEigen, Fin.sum_univ_two])

/-- The genuinely off-grid phase -1/4 has two nonzero branches on the two-site clock. -/
theorem offgrid_kernel_zero : qpeKernel 2 (-1/4) (0 : Fin 2) = (1-Complex.I)/2 := by
  rw [(offgrid_phase_kernel_formula 2 (-1/4) (0 : Fin 2) (by decide)).2.1]
  norm_num only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_div, sub_zero, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  have he : 2*(Real.pi : ℂ)*Complex.I*(((1 : ℝ) : ℂ) * ((-(1/4 : ℝ) : ℂ))) = -(Real.pi : ℂ)/2*Complex.I := by
    push_cast
    ring
  rw [Complex.ofReal_neg, he, Complex.exp_neg_pi_div_two_mul_I]
  ring

theorem offgrid_weight : ‖qpeKernel 2 (-1/4) (0 : Fin 2)‖^2 = (1/2 : ℝ) := by
  rw [offgrid_kernel_zero, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq, Complex.normSq_apply]

theorem branch_weight_half (i : Fin 2) : branchWeight halfEigen (0 : Fin 2) i = 1/4 := by
  change (1/2 : ℝ)*‖qpeKernel 2 (-(1/2)/2) (0 : Fin 2)‖^2 = 1/4
  rw [show -(1/2 : ℝ)/2 = -1/4 by norm_num, offgrid_weight]
  norm_num

theorem branch_mass_half : branchTotal halfEigen (0 : Fin 2) = 1/2 := by
  norm_num [branchTotal, branch_weight_half, Fin.sum_univ_two]

/-- The normalized conditional state at label 0 is still a mixed state; the full `FullEq2` does not license claiming a Ket0 outcome. -/
example : IsDensityOperator (normalizedPositiveBranch (offgridBranch 2 2 halfEigen 1 0)) ∧
    normalizedPositiveBranch (offgridBranch 2 2 halfEigen 1 0) ≠
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  have hp : 0 < branchTotal halfEigen (0 : Fin 2) := by rw [branch_mass_half]; norm_num
  rw [normalized_offgrid_posterior halfEigen 1 (Submonoid.one_mem _)
    (by intro i; norm_num [halfEigen]) 0 hp]
  have hpost : (posterior halfEigen (by intro i; norm_num [halfEigen]) 0 hp).prob = halfEigen := by
    funext i
    change branchWeight halfEigen 0 i / branchTotal halfEigen 0 = 1/2
    rw [branch_weight_half, branch_mass_half]
    norm_num
  rw [hpost]
  refine ⟨mixed_density, ?_⟩
  intro h
  have hh := congrArg (fun A : Operator 2 => A 1 1) h
  norm_num [spectralState, halfEigen, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket] at hh

/-- The posterior purity bound genuinely needs the contamination term; the nonzero contamination cannot vanish. -/
example : (posterior halfEigen (by intro i; norm_num [halfEigen]) (0 : Fin 2)
    (by rw [branch_mass_half]; norm_num)).prob 0 = 1/2 := by
  change branchWeight halfEigen 0 0/branchTotal halfEigen 0 = 1/2
  rw [branch_weight_half, branch_mass_half]
  norm_num

def Z : Operator 2 := diagonal ![1,-1]
theorem Z_hermitian : Z.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  change star (![1,-1] : Fin 2 → ℂ) = ![1,-1]
  ext i
  fin_cases i <;> simp

example : (povmLaw (observablePOVM Z Z_hermitian) mixed mixed_density).expect
    Z_hermitian.eigenvalues = 0 := by
  rw [observable_mean]
  norm_num [Z, mixed, spectralState, halfEigen, trace, Fin.sum_univ_two]

def axes : POVM (Fin 2) (Fin 2) := basisPOVM 1 (Submonoid.one_mem _)
def sign : Fin 2 → ℝ := ![1,-1]

theorem axes_prob (i : Fin 2) : (povmLaw axes mixed mixed_density).prob i = 1/2 := by
  rw [povmLaw_prob, show ((axes.mats i).mat) = outerProduct (fun j : Fin 2 => (1 : Operator 2) j i)
    from basisPOVM_effect 1 (Submonoid.one_mem _) i]
  fin_cases i <;> norm_num [mixed, spectralState, halfEigen, trace, Fin.sum_univ_two,
    Matrix.mul_apply, outerProduct_apply, Matrix.one_apply]

theorem axes_moments : (povmLaw axes mixed mixed_density).expect sign = 0 ∧
    (povmLaw axes mixed mixed_density).variance sign = 1 := by
  constructor
  · norm_num [FinDist.expect, axes_prob, sign, Fin.sum_univ_two]
  · have hm : (povmLaw axes mixed mixed_density).expect sign = 0 := by
      norm_num [FinDist.expect, axes_prob, sign, Fin.sum_univ_two]
    simp only [FinDist.variance, hm]
    norm_num [FinDist.expect, axes_prob, sign, Fin.sum_univ_two]

/-- Genuine tensor-product Kraus records: each raw record of the two observations has mass 1/4. -/
example (ω : Fin 2 → Fin 2) :
    (freshPovmLaw (fun _ : Fin 2 => 2) (fun _ => axes) (fun _ => mixed) (fun _ => mixed_density)).prob ω = 1/4 := by
  rw [freshPovmLaw_prob]
  norm_num [axes_prob, Fin.prod_univ_two]

/-- For any m>0, the same genuine sample has mean 0 and mean squared error 1/m. -/
example (m : ℕ) (hm : 0 < m) :
    (freshPovmLaw (fun _ : Fin m => 2) (fun _ => axes) (fun _ => mixed) (fun _ => mixed_density)).expect
      (fun ω => (FinDist.avg sign ω)^2) = 1/(m : ℝ) := by
  have h := (fresh_mean_variance_tail axes mixed mixed_density sign hm 1 (by norm_num)).2.1
  simpa only [axes_moments.1, axes_moments.2, sub_zero] using h

/-- Nonzero spectral tail: 3/4 of the principal component is kept, the discarded tail has norm 1/4, and the rank is ≤ 1. -/
def unequal : Fin 2 → ℝ := ![3/4,1/4]
example : (spectralState (1 : Operator 2) unequal - principalState 1 unequal {0}).traceNorm = 1/4 := by
  rw [principal_tail 1 unequal (Submonoid.one_mem _) (by intro i; fin_cases i <;> norm_num [unequal])]
  norm_num [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, unequal]

example : (principalState (1 : Operator 2) unequal {0}).rank ≤ 1 := by
  simpa using principal_rank (1 : Operator 2) unequal {0}

example : normalizedPositiveBranch (principalState (1 : Operator 2) unequal {0}) =
    outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  rw [principal_singleton_normalized (1 : Operator 2) unequal (Submonoid.one_mem _) 0 (by norm_num [unequal])]
  congr 1

/-- A nondegenerate public threshold run: the genuine conditional state is close to Ket0 with error ≤ 1/6; no success or cost certificates are fed in. -/
example :
    let ρ := spectralState (1 : Operator 2) unequal
    let M := (sineSchedule (1/16) (1/16)).1
    let n := (sineSchedule (1/16) (1/16)).2
    let hM := (sineSchedule_valid (1/16) (1/16) (by norm_num) (by norm_num)).1
    let A := sineSelected (n := n) hM ρ (principalLabels M (1/2))
    0 < (trace A).re ∧ IsDensityOperator (normalizedPositiveBranch A) ∧
      (normalizedPositiveBranch A - outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))).traceNorm ≤ 1/6 := by
  have hρ : IsDensityOperator (spectralState (1 : Operator 2) unequal) :=
    spectralState_density 1 unequal (Submonoid.one_mem _)
      (by intro i; fin_cases i <;> norm_num [unequal]) (by norm_num [unequal, Fin.sum_univ_two])
  have hS : principalIndices unequal (1/2) = {0} := by
    ext i
    fin_cases i <;> norm_num [principalIndices, unequal]
  have hc := threshold_principal_correctness (spectralState (1 : Operator 2) unequal) 1 unequal
    hρ (Submonoid.one_mem _) rfl (by intro i; fin_cases i <;> norm_num [unequal])
    (1/2) (1/16) (1/16) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [unequal]) (by rw [hS]; norm_num [unequal])
  dsimp only at hc ⊢
  rw [hS] at hc
  refine ⟨hc.1,hc.2.1, ?_⟩
  have hn : normalizedPositiveBranch (principalState (1 : Operator 2) unequal {0}) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
    rw [principal_singleton_normalized 1 unequal (Submonoid.one_mem _) 0 (by norm_num [unequal])]
    congr 1
  have hb := hc.2.2.1
  rw [hn] at hb
  norm_num [unequal] at hb
  exact hb

/-- The sine clock really attaches to the actual interpreter; here the exact, separately accounted nonzero resources are verified. -/
example : copyQPEProgramResources 7 (Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.SinEnvelopeHHLConsumers.sinEnvelopePhaseCircuit (I := Fin 2) 4 (by decide)) =
    (21,21,21,0) := (sine_counts (D := 2) (M := 4) (by decide) 7).1

example : batchSourceUses 7 (Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.SinEnvelopeHHLConsumers.sinEnvelopePhaseCircuit (I := Fin 2) 4 (by decide)) 5 = 110 := by
  rw [sine_batch_source_uses]

example (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : 2 ≤ (sineSchedule ε δ).1 ∧
    0 < (sineSchedule ε δ).2 := by
  exact ⟨(sineSchedule_valid ε δ hε hδ).1, (sineSchedule_valid ε δ hε hδ).2.1⟩

example : IsDensityOperator (processState (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2).map) :=
  process_density (by decide) _ (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2).completelyPositive (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2).tracePreserving

/-- The Choi state of the identity process retains nonzero entanglement coherence and cannot be replaced by a classical diagonal table. -/
example : processState (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2).map 0 3 = 1/2 := by
  norm_num [processState, relabelGate, Qatlib.Concepts.ChannelTheory.Stinespring.ChoiMatrix,
    Qatlib.Concepts.ChannelTheory.Stinespring.matrixUnit, Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id, finProdFinEquiv,
    Matrix.single, Fin.divNat, Fin.modNat]

example : ((2 : ℂ)⁻¹ • Qatlib.Concepts.ChannelTheory.Stinespring.omegaMatrix 2).PosSemidef ∧
    trace ((2 : ℂ)⁻¹ • Qatlib.Concepts.ChannelTheory.Stinespring.omegaMatrix 2) = 1 :=
  process_source_input 2 (by decide)

end
end QatlibTests.Qpca
