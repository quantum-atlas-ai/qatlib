/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.LindbladFlow.GkslSemigroup.QuantumGibbs
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuantumGibbsRefinedDefs

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Strict consumer for the quantum Gibbs construction.
This file is a *strict consumer*: it re-derives the published facts from the
construction modules, so a regression in the construction breaks this file.
Import wiring alone is not mathematical completion evidence. -/
set_option autoImplicit false

/-! ## Consumers: the unknown-H energy instrument -/

open Matrix
open scoped Classical BigOperators ComplexOrder

/-- **The branches of the energy-label instrument are spectral-projector
conjugations** (the actual channel, not a probabilistic-layer description). -/
theorem s1_energy_instrument_branch {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (j : Fin G.levels) (X : Operator D) :
    (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument O G).branch j X
      = Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyBinProjector O G j * X * Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyBinProjector O G j :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument_branch O G j X

/-- **Label counting**: the sum of the outcome masses over all energy labels
equals the trace of the input. -/
theorem s1_energy_instrument_label_mass {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (X : Operator D) :
    (∑ j : Fin G.levels, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument O G) X j) = (Matrix.trace X).re :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument_labelMass O G X

/-- **Reference-system contraction**: forgetting the instrument outcome does not
change the marginal state on the reference system. -/
theorem s1_energy_instrument_reference_marginal {D R : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (ρ : Matrix (Fin D × Fin R) (Fin D × Fin R) ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst (∑ j : Fin G.levels,
        Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft ((Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument O G).branch j) ρ) = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst ρ :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyInstrument_referenceMarginal O G ρ

/-- **Orthogonal resolution into labels** (the degenerate spectrum is merged
into a single label at once). -/
theorem s1_energy_bin_resolution {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    (∑ j : Fin G.levels, Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyBinProjector O G j) = 1 :=
  (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyBinProjector_resolution O G).2.2

/-- **Degenerate-spectrum consistency**: two eigen-indices with the same energy
fall on the same label. -/
theorem s1_degenerate_level_same_label {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (i j : Fin D) (h : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.energyLevel O i = Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.energyLevel O j) :
    Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.energyLabelMap O G i = Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.energyLabelMap O G j :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyLabelMap_const_on_level O G i j h

/-- **The QPE readout amplitude** is a Dirichlet-type finite sum. -/
theorem s1_qpe_readout_amplitude (M : ℕ) (hM : 0 < M) (lam : ℂ) (j : Fin M) :
    ((QFTMatrix M)ᴴ *ᵥ (fun x => (Real.sqrt (M : ℝ) : ℂ)⁻¹ * lam ^ (x.val : ℕ))) j
      = Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpeReadoutAmplitude { levels := M, levelsPos := hM } lam j :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qft_readout_amplitude M hM lam j

/-- **The phase-error bound of finite-precision QPE**: the amplitude of the
readout probability is controlled by the distance between the eigenvalue and
the grid point. -/
theorem s1_qpe_phase_error (M : ℕ) (hM : 0 < M) (lam : ℂ) (j : Fin M) (hlam : ‖lam‖ = 1) :
    1 - (M : ℝ)⁻¹ * ((M * (M - 1) : ℝ) / 2) * ‖lam - primRoot M ^ ((j.val : ℤ))‖
      ≤ ‖Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpeReadoutAmplitude { levels := M, levelsPos := hM } lam j‖ :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpe_phase_error_bound M hM lam j hlam

/-- **The QPE circuit is unitary** (it depends only on the coherent time
evolution). -/
theorem s1_qpe_circuit_unitary {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeCircuit O G ∈ Matrix.unitaryGroup (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) ℂ :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpeCircuit_unitary O G

/-- **QPE Kraus completeness on the joint space** (the source of CP/TNI). -/
theorem s1_qpe_kraus_complete {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    (∑ j : Fin G.levels, (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G j)ᴴ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G j)) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpeKraus_complete O G

/-! ## Consumers: the accept-reject-restore joint law -/

/-- **The accept mass is nonnegative**. -/
theorem s1_accept_mass_nonneg {M : ℕ} (accept : Fin M → ℝ) (propose : Fin M → Fin M → ℝ)
    (ha : ∀ k, 0 ≤ accept k) (hp : ∀ k j, 0 ≤ propose k j) (j : Fin M) :
    0 ≤ Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass M accept propose j :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass_nonneg accept propose ha hp j

/-- **The accept mass is at most 1** (the rejection probability is nonnegative). -/
theorem s1_accept_mass_le_one {M : ℕ} (accept : Fin M → ℝ) (propose : Fin M → Fin M → ℝ)
    (ha : ∀ k, accept k ≤ 1) (hp : ∀ k j, 0 ≤ propose k j)
    (hrow : ∀ j, (∑ k, propose k j) = 1) (j : Fin M) :
    Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass M accept propose j ≤ 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass_le_one accept propose ha hp hrow j

/-- **The A/B criteria**: the accept part and the reject part form a partition
of unity. -/
theorem s1_accept_reject_partition {M : ℕ} (accept : Fin M → ℝ) (propose : Fin M → Fin M → ℝ)
    (ha : ∀ k, accept k ≤ 1) (hp : ∀ k j, 0 ≤ propose k j)
    (hrow : ∀ j, (∑ k, propose k j) = 1) (j : Fin M) :
    Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass M accept propose j + (1 - Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptMass M accept propose j) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.acceptReject_partition accept propose ha hp hrow j

/-- **The Doeblin lower bound gives `eta < 1`**. -/
theorem s1_chain_minorization {M : ℕ} {T : Fin M → Fin M → ℝ}
    (d : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ChainMinorization M T) : 0 < d.epsilon ∧ d.epsilon < 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.chainMinorization_pos d

/-! ## Consumers: Gibbs stationarity, the mixing budget, and the cost -/

/-- **The Gibbs reference state** is exactly the Gibbs density of the fixed
library. -/
theorem s1_gibbs_state_eq {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (β : ℝ) :
    Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.gibbsState O β = Qatlib.Concepts.LindbladFlow.GkslSemigroup.gibbsDensity O.ham β :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.gibbsState_eq O β

/-- **Gibbs stationarity** (under the unified KMS normal form). -/
theorem s1_gibbs_stationary {D : ℕ} (G : Qatlib.Concepts.LindbladFlow.GkslSemigroup.GKSL D)
    (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (β : ℝ)
    (h : Qatlib.Concepts.LindbladFlow.GkslSemigroup.KMSNormalForm G (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.gibbsState O β)) :
    Qatlib.Concepts.LindbladFlow.GkslSemigroup.IsStationary G (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.gibbsState O β) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.gibbsState_stationary G O β h

/-- **The mixing budget** (under the closed spectral-gap-to-mixing contract). -/
theorem s1_mixing_budget {D : ℕ} (G : Qatlib.Concepts.LindbladFlow.GkslSemigroup.GKSL D)
    (ρ : Operator D) (γ : ℝ)
    (hKMS : Qatlib.Concepts.LindbladFlow.GkslSemigroup.KMSNormalForm G ρ)
    (hGap : Qatlib.Concepts.LindbladFlow.GkslSemigroup.SpectralGapPositive G ρ γ)
    (hMix : Qatlib.Concepts.LindbladFlow.GkslSemigroup.TraceMixingFromGap)
    (σ : Operator D) (hσ : Qatlib.Foundations.PureStateMath.IsDensityOperator σ)
    (t : ℝ) (ht : 0 ≤ t) :
    Qatlib.Concepts.LindbladFlow.GkslSemigroup.traceDistance
        (Qatlib.Concepts.LindbladFlow.GkslSemigroup.lindbladSemigroup G t σ) ρ
      ≤ Real.exp (-γ * t)
        * Real.sqrt (2 * Qatlib.Concepts.LindbladFlow.GkslSemigroup.relativeEntropy σ ρ) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.mixing_budget G ρ γ hKMS hGap hMix σ hσ t ht

/-- **The cost ledger**: the number of levels and controlled-power applications
of the QPE energy measurement. -/
theorem s1_cost_ledger {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeCostLedger O G).levels = G.levels ∧
      (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeCostLedger O G).controlledPowers = G.levels ∧
      (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeCostLedger O G).inverseQftGates = G.levels ∧
      (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeCostLedger O G).controlledSystemQubits = D :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpeCostLedger_counts O G

/-! ## Further consumers: exact readout and label resolution -/

/-- **The exponential identity at the phase-grid points**:
`exp(2πn/M · I) = ζ^n`. This is the algebraic junction between the unknown-H
energy instrument and the QPE readout. -/
theorem s1_exp_mul_I_eq_primRoot (M : ℕ) (n : ℕ) (x : ℝ)
    (hx : x = (n : ℝ) * (2 * Real.pi) / (M : ℝ)) :
    Complex.exp (x * Complex.I) = primRoot M ^ n :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.exp_mul_I_eq_primRoot M n x hx

/-- **The QPE readout agrees with the energy label** (the core identity): when
the energy lies on the phase grid, the QPE circuit reads out that label exactly
(with probability 1), and the system state is not perturbed. -/
theorem s1_qpe_readout_exact_label {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (ψ : QState (Fin D)) (E : ℝ) (j : Fin G.levels)
    (hψn : Normalized ψ)
    (hψ : O.ham *ᵥ ψ = (E : ℂ) • ψ)
    (hgrid : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.phaseIndexReal G O.time E = (j.val : ℝ)) :
    ApplyGate (TensorGate (QFTMatrix G.levels)ᴴ (1 : Operator D))
        (ControlledPowers O.evolution G.levels *ᵥ
          TensorState (fun _ : Fin G.levels => (Real.sqrt (G.levels : ℝ) : ℂ)⁻¹) ψ)
      = TensorState (Ket j) ψ ∧
    MeasureProb (ApplyGate (TensorGate (QFTMatrix G.levels)ᴴ (1 : Operator D))
        (ControlledPowers O.evolution G.levels *ᵥ
          TensorState (fun _ : Fin G.levels => (Real.sqrt (G.levels : ℝ) : ℂ)⁻¹) ψ))
        ({j} ×ˢ (Finset.univ : Finset (Fin D))) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.qpe_readout_exact_label O G ψ E j hψn hψ hgrid

/-- **The resolution of the energy labels (alias width)**: two energies at the
same phase-grid index differ by at most one grid spacing `2π/(t·levels)`. -/
theorem s1_energy_label_alias_width {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) (E E' : ℝ)
    (h : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.phaseIndex G O.time E = Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.phaseIndex G O.time E') :
    |E - E'| ≤ 2 * Real.pi / (O.time * (G.levels : ℝ)) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.energyLabel_alias_width O G E E' h

/-! ## Further consumers: the density-layer accept-reject-restore joint law -/

/-- **The `K†K` of the accept branch**: `α_j · V†P_jV` (the accept probability
times the arrival probability). -/
theorem s1_accept_kraus_KK {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M) (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D)
    (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (j : Fin M) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisAcceptKraus P Q α j)ᴴ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisAcceptKraus P Q α j)
      = (α.weight j : ℂ) • (Q.unitaryᴴ * (P.proj j * Q.unitary)) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisAcceptKraus_KK P Q α j

/-- **The `K†K` of the reject branch**: `(1-α_j) · V†P_jV`. -/
theorem s1_reject_kraus_KK {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M) (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D)
    (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (j : Fin M) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j)ᴴ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j)
      = (1 - (α.weight j : ℂ)) • (Q.unitaryᴴ * (P.proj j * Q.unitary)) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisRejectKraus_KK P Q α j

/-- **Joint Kraus completeness**: the Kraus families of the accept and reject
branches sum to the identity matrix (CP/TP). -/
theorem s1_metropolis_joint_kraus_complete {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) :
    (∑ jb : Fin M × Fin 2,
        (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisJointKraus P Q α jb)ᴴ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisJointKraus P Q α jb)) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointKraus_complete P Q α

/-- **Total mass conservation of the joint law**. -/
theorem s1_metropolis_joint_total {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (ρ : Operator D) :
    (∑ jb : Fin M × Fin 2, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument P Q α) ρ jb)
      = (Matrix.trace ρ).re :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_total P Q α ρ

/-- **The joint law is a probability distribution** (density input). -/
theorem s1_metropolis_joint_is_probability {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (ρ : Operator D)
    (hρ : Qatlib.Foundations.PureStateMath.IsDensityOperator ρ) :
    (∑ jb : Fin M × Fin 2, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument P Q α) ρ jb) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_isProbability P Q α ρ hρ

/-- **Reference-system contraction** (arbitrary reference systems). -/
theorem s1_metropolis_joint_reference_marginal {D M R : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M)
    (ρ : Matrix (Fin D × Fin R) (Fin D × Fin R) ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst (∑ jb : Fin M × Fin 2,
        Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft ((Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument P Q α).branch jb) ρ) = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst ρ :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_referenceMarginal P Q α ρ

/-- **Trace non-increase on an arbitrary reference system**. -/
theorem s1_metropolis_joint_tni {D M R : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M)
    (ρ : Matrix (Fin D × Fin R) (Fin D × Fin R) ℂ)
    (hρ : ρ.PosSemidef) (jb : Fin M × Fin 2) :
    (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft ((Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument P Q α).branch jb) ρ)).re
      ≤ (Matrix.trace ρ).re :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_tni P Q α ρ hρ jb

/-- **The B criterion**: for a non-commuting proposal, the reject branch returns
the genuine density-layer output. -/
theorem s1_metropolis_reject_branch_general {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (ρ : Operator D) (j : Fin M) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j) * ρ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j)ᴴ
      = (1 - (α.weight j : ℂ))
          • ((Q.inverse * P.proj j * Q.unitary) * ρ
            * (Q.inverse * P.proj j * Q.unitary)ᴴ) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisReject_branch_general P Q α ρ j

/-- **The A criterion**: when the proposal commutes with the energy-label
projector, the reject branch is exactly the Lüders projection of the input. -/
theorem s1_metropolis_reject_branch_commuting {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (ρ : Operator D) (j : Fin M)
    (hcomm : Q.unitary * P.proj j = P.proj j * Q.unitary) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j) * ρ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j)ᴴ
      = (1 - (α.weight j : ℂ)) • (P.proj j * ρ * P.proj j) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisReject_branch_commuting P Q α ρ j hcomm

/-- **The restoration corollary of the A criterion**: when the input lies inside
the energy layer, the reject branch restores it as it was. -/
theorem s1_metropolis_reject_branch_restores {D M : ℕ} (P : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors D M)
    (Q : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle D) (α : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights M) (ρ : Operator D) (j : Fin M)
    (hcomm : Q.unitary * P.proj j = P.proj j * Q.unitary)
    (hsupp : P.proj j * ρ = ρ) (hherm : ρᴴ = ρ) :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j) * ρ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus P Q α j)ᴴ
      = (1 - (α.weight j : ℂ)) • ρ :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisReject_branch_restores P Q α ρ j hcomm hsupp hherm

/-! ### Degenerate instances: a single label and a one-qubit system -/

/-- **The degenerate single-label projector family** (on `Fin 1` there is only
the identity projection). -/
noncomputable def oneLabelProjectors : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.LabelProjectors 1 1 where
  proj := fun _ => 1
  hermitian := by
    intro j
    simp
  idempotent := by
    intro j
    simp
  orthogonality := by
    intro j k hjk
    have hjk' : j = k := by
      apply Fin.ext
      have hj := j.isLt
      have hk := k.isLt
      omega
    exact absurd hjk' hjk
  total := by
    ext i j
    simp

/-- **The degenerate proposal**: the identity proposal on the one-qubit system. -/
noncomputable def oneProposal : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.ProposalOracle 1 where
  unitary := 1
  unitary_mem := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp
  inverse := 1
  inverse_mem := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp
  inverse_mul := by simp
  inverse_mul' := by simp

/-- **The degenerate accept weights**: `α = 0` (always reject). -/
noncomputable def zeroAcceptWeights : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights 1 where
  weight := fun _ => 0
  nonneg := by intro j; simp
  le_one := by intro j; simp

/-- **The degenerate accept weights**: `α = 1` (always accept). -/
noncomputable def oneAcceptWeights : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.AcceptWeights 1 where
  weight := fun _ => 1
  nonneg := by intro j; simp
  le_one := by intro j; simp

/-- The identity on the one-qubit system is a density operator (the actual input
of the degenerate branches). -/
theorem s1_one_is_density : Qatlib.Foundations.PureStateMath.IsDensityOperator (1 : Operator 1) :=
  ⟨Matrix.PosSemidef.one, by simp⟩

/-- **The joint law is a probability distribution on the degenerate instance**
(`α = 0`, always reject). -/
theorem s1_metropolis_degenerate_probability :
    (∑ jb : Fin 1 × Fin 2,
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument oneLabelProjectors oneProposal
          zeroAcceptWeights) (1 : Operator 1) jb) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_isProbability oneLabelProjectors oneProposal zeroAcceptWeights
    (1 : Operator 1) s1_one_is_density

/-- **The joint law is a probability distribution on the degenerate instance**
(`α = 1`, always accept). -/
theorem s1_metropolis_degenerate_probability_accept :
    (∑ jb : Fin 1 × Fin 2,
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJointInstrument oneLabelProjectors oneProposal
          oneAcceptWeights) (1 : Operator 1) jb) = 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisJoint_isProbability oneLabelProjectors oneProposal oneAcceptWeights
    (1 : Operator 1) s1_one_is_density

/-- **The A criterion holds on the degenerate instance** (the identity proposal
commutes with the projector). -/
theorem s1_metropolis_degenerate_commuting :
    (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus oneLabelProjectors oneProposal zeroAcceptWeights 0)
        * (1 : Operator 1)
        * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.metropolisRejectKraus oneLabelProjectors oneProposal zeroAcceptWeights 0)ᴴ
      = (1 - (0 : ℂ)) • ((1 : Operator 1) * (1 : Operator 1) * (1 : Operator 1)) :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisReject_branch_commuting oneLabelProjectors oneProposal zeroAcceptWeights
    (1 : Operator 1) 0 (by simp [oneProposal, oneLabelProjectors])

/-! ## Further consumers: the cost ledger of the Metropolis step -/

/-- **The Metropolis-step cost ledger**: the controlled powers and inverse-QFT
gate counts of the energy measurement, the numbers of proposal and rewind
applications, the number of controlled qubits, and the number of classical
readout bits. -/
theorem s1_metropolis_step_ledger {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).energyControlledPowers = G.levels ∧
      (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).energyInverseQftGates = G.levels ∧
      (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).proposalApplications = 1 ∧
      (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).rewindApplications = 1 ∧
      (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).controlledSystemQubits = D ∧
      (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).classicalReadoutBits = Nat.log2 G.levels + 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger_counts O G

/-- **An upper bound on the number of classical readout bits**. -/
theorem s1_metropolis_step_readout_le {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) :
    (Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger O G).classicalReadoutBits ≤ G.levels + 1 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.StageAQUANTUMGIBBS.metropolisStepLedger_readout_le O G
