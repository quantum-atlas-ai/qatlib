/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuantumGibbsRefinedDefs
public import Qatlib.Papers.QMetropolis11.GibbsMixing.GibbsMetropolis
public import Qatlib.Papers.QMetropolis11.GibbsMixing.GibbsMetropolisDefs

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Papers.QMetropolis11.GibbsMixing
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.RiskEstimation.PopulationGap

/-! Strict regression consumers for the Gibbs–Metropolis fair-bit acceptance
construction.  This file is a *strict consumer*: it re-derives the published
facts from the construction modules, so a regression in the construction breaks
this file.  Import wiring alone is not mathematical completion evidence. -/
set_option autoImplicit false

/-! ## Consumers: reliable binary-rational approximation of arbitrary real weights -/

open Matrix
open scoped Classical BigOperators ComplexOrder

/-- **The acceptance mass lies in `[0,1]`**. -/
theorem s2_fair_bit_accept_mem (k : ℕ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    0 ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k f ∧ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k f ≤ 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept_mem k f hf0 hf1

/-- **Reliable approximation**: the actual acceptance probability differs from
the exact acceptance rate by at most `2^{-k}`. -/
theorem s2_fair_bit_accept_error (k : ℕ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    |Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k f - f| ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept_error k f hf0 hf1

/-- **Degenerate branch**: for `f = 0` the kernel never accepts. -/
theorem s2_fair_bit_accept_zero (k : ℕ) : Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k 0 = 0 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept_zero k

/-- **Degenerate branch**: for `f = 1` the acceptance mass lies in
`[1 - 2^{-k}, 1]`. -/
theorem s2_fair_bit_accept_one_lower (k : ℕ) : 1 - Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept_one_lower k

/-- **Complete decomposition into coin branches**: the acceptance and rejection
branch masses sum to 1. -/
theorem s2_fair_bit_branch_mass_sum (k : ℕ) (f : ℝ) :
    Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k f false + Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k f true = 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass_sum k f

/-! ## Consumers: unknown-H mixed QPE → fair-bit Boltzmann acceptance -/

/-- **Joint Kraus completeness** (the source of CP/TP): the Kraus families of
the acceptance and rejection branches sum to the identity matrix. -/
theorem s2_qpe_fair_bit_kraus_complete {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (β : ℝ) (k : ℕ) (old : Fin G.levels) :
    (∑ zb : Fin G.levels × Bool,
        (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb)ᴴ * (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb)) = 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus_complete O G β k old

/-- **Branch completeness on a single label**: the acceptance and rejection
branches together reconstruct the QPE label branch. -/
theorem s2_qpe_fair_bit_branch_complete {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (k : ℕ) (z : Fin G.levels) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∑ b : Bool, (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.acceptScale (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k f b) • (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z))ᴴ
        * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.acceptScale (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k f b) • (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z))
      = (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z)ᴴ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBit_branch_complete O G k z f hf0 hf1

/-- **The actual shape of the joint branch**: a branch is the QPE label branch
scaled by the square root of the fair-bit acceptance mass (not an externally
attached probability table). -/
theorem s2_qpe_fair_bit_branch_eq {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (β : ℝ) (k : ℕ) (old : Fin G.levels) (z : Fin G.levels) (b : Bool)
    (ρ : Matrix (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) ℂ) :
    (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old (z, b)) * ρ * (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old (z, b))ᴴ
      = ((Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k (Qatlib.Concepts.RiskEstimation.PopulationGap.labelAcceptance O.time G.levels β old z) b
          : ℝ) : ℂ)
          • ((Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z) * ρ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z)ᴴ) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBit_branch_eq O G β k old z b ρ

/-! ## Consumers: the finite-precision acceptance perturbation of detailed balance -/

/-- **Finite-precision detailed-balance error**: the pairwise detailed-balance
violation is at most `2^{-k}·(e_i + e_j)`. -/
theorem s2_fair_bit_detailed_balance_error {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ)
    (i j : Fin D) :
    |Real.exp (-β * E i) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k (thermalAcceptance E β i j)
      - Real.exp (-β * E j) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k (thermalAcceptance E β j i)|
      ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k * (Real.exp (-β * E i) + Real.exp (-β * E j)) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept_detailed_balance_error E β k i j

/-! ## Consumers: the transition kernel under binary-rational acceptance -/

/-- **The off-diagonal entries** are the binary-rational acceptance rates
divided by the number of states. -/
theorem s2_fair_bit_kernel_offdiag {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ)
    (hD : 0 < D) (i j : Fin D) (hij : i ≠ j) :
    Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j = Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitAccept k (thermalAcceptance E β i j) / (D : ℝ) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_offdiag E β k hD i j hij

/-- **The off-diagonal entries are nonnegative**. -/
theorem s2_fair_bit_kernel_offdiag_nonneg {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ)
    (hD : 0 < D) (i j : Fin D) (hij : i ≠ j) :
    0 ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_offdiag_nonneg E β k hD i j hij

/-! ## Consumers: the cost ledger of a single Gibbs–Metropolis run -/

/-- **The cost ledger, counted entry by entry**. -/
theorem s2_gibbs_run_ledger_counts (D levels k n : ℕ) :
    (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).energyMeasurements = n ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).controlledPowers = n * levels ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).inverseQftGates = n * levels ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).proposalGates = n ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).coinBits = n * k ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).quantumPeak = levels + D ∧
      (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger D levels k n).classicalPeak = k :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.gibbsRunLedger_counts D levels k n

/-- **Branch-by-branch mass**: the mass of a joint branch equals the fair-bit
branch mass times the QPE label branch mass (a multiplicative separation at the
density-matrix level). -/
theorem s2_qpe_fair_bit_branch_mass {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid)
    (β : ℝ) (k : ℕ) (old : Fin G.levels) (ρ : Matrix (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) ℂ)
    (z : Fin G.levels) (b : Bool) :
    Matrix.trace ((Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old (z, b)) * ρ
      * (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old (z, b))ᴴ)
      = ((Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitBranchMass k (Qatlib.Concepts.RiskEstimation.PopulationGap.labelAcceptance O.time G.levels β old z) b
          : ℝ) : ℂ)
          * Matrix.trace ((Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z) * ρ * (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.qpeKraus O G z)ᴴ) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBit_branchMass O G β k old ρ z b

/-- **Row stochasticity**: every row of the transition kernel under
binary-rational acceptance sums to 1. -/
theorem s2_fair_bit_kernel_row_sum {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (i : Fin D) : ∑ j : Fin D, Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j = 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_row_sum E β k hD i

/-- **The diagonal entries are strictly positive**: the mass of staying put is
at least `1/D` (a mixing lower bound independent of the precision of the
acceptance rates). -/
theorem s2_fair_bit_kernel_diag_pos {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (i : Fin D) : 0 < Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i i :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_diag_pos E β k hD i

/-! ## Consumers, continued: trace preservation of the joint fair-bit channel -/

/-- **Total trace preservation of the joint channel**: the acceptance and
rejection branches together preserve the trace of the input. -/
theorem s2_qpe_fair_bit_total {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) (β : ℝ) (k : ℕ)
    (old : Fin G.levels) (ρ : Matrix (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) ℂ) :
    (∑ zb : Fin G.levels × Bool,
      Matrix.trace ((Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb) * ρ
        * (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb)ᴴ)) = Matrix.trace ρ :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBit_total O G β k old ρ

/-- **Probabilistic**: on inputs of trace 1 the total mass is 1. -/
theorem s2_qpe_fair_bit_total_eq {D : ℕ} (O : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.EnergyOracle D) (G : Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.PhaseGrid) (β : ℝ)
    (k : ℕ) (old : Fin G.levels) (ρ : Matrix (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) (Qatlib.Concepts.MbqcFlow.FlowDecision.StageAQUANTUMGIBBS.QpeSpace G D) ℂ)
    (hρ : Matrix.trace ρ = 1) :
    (∑ zb : Fin G.levels × Bool,
      Matrix.trace ((Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb) * ρ
        * (Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBitKraus O G β k old zb)ᴴ)) = 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.qpeFairBit_total_eq O G β k old ρ hρ

/-! ## Consumers: the acceptance-part weights and pairwise detailed balance -/

/-- **The acceptance weights are nonnegative**. -/
theorem s2_temme_accept_weight_nonneg {D : ℕ} (E : Fin D → ℝ)
    (ens : Qatlib.Concepts.RiskEstimation.PopulationGap.ProposalEnsemble D) (β : ℝ)
    (hEns : Qatlib.Concepts.RiskEstimation.PopulationGap.proposalEnsembleLegal ens)
    (i j : Fin D) (c : Fin ens.count) : 0 ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.temmeAcceptWeight E ens β i j c :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.temmeAcceptWeight_nonneg E ens β hEns i j c

/-- **Pairwise detailed balance for the acceptance part**. -/
theorem s2_temme_accept_detailed_balance {D : ℕ} (E : Fin D → ℝ)
    (ens : Qatlib.Concepts.RiskEstimation.PopulationGap.ProposalEnsemble D) (β : ℝ)
    (hEns : Qatlib.Concepts.RiskEstimation.PopulationGap.proposalEnsembleLegal ens)
    (i j : Fin D) (c : Fin ens.count) :
    Real.exp (-β * E i) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.temmeAcceptWeight E ens β i j c
      = Real.exp (-β * E j) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.temmeAcceptWeight E ens β j i c :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.temmeAccept_detailed_balance E ens β hEns i j c

/-! ## Consumers: approximate stationarity and the minorization constant -/

/-- **Approximate stationarity**: after one binary-rational transition the
pointwise deviation of the Gibbs distribution is at most the grid. -/
theorem s2_fair_bit_approx_stationary {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (j : Fin D) :
    |(∑ i : Fin D, (diagonalGibbsDist D hD E β).prob i * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j)
      - (diagonalGibbsDist D hD E β).prob j| ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_approxStationary E β k hD j

/-- **The minorization constant is admissible**. -/
theorem s2_fair_bit_minorization_const {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (R : ℝ) (hβ : 0 ≤ β) (hE : ∀ i, 0 ≤ E i) (hER : ∀ i, E i ≤ R)
    (hgrid : Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k < Real.exp (-β * R)) :
    0 < Real.exp (-β * R) * (Real.exp (-β * R) - Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k) ∧
      Real.exp (-β * R) * (Real.exp (-β * R) - Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k) < 1 :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_minorization_const E β k hD R hβ hE hER hgrid

/-- **The minorization criterion**: `η·π_j ≤ K(i,j)`. -/
theorem s2_fair_bit_minorization {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (R : ℝ) (hβ : 0 ≤ β) (hE : ∀ i, 0 ≤ E i) (hER : ∀ i, E i ≤ R)
    (hgrid : Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k < Real.exp (-β * R)) (i j : Fin D) :
    Real.exp (-β * R) * (Real.exp (-β * R) - Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k)
        * (diagonalGibbsDist D hD E β).prob j
      ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_minorization E β k hD R hβ hE hER hgrid i j

/-! ## Consumers: error accumulation and budget -/

/-- **One-step error accumulation**. -/
theorem s2_fair_bit_step_defect_le {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (p : Fin D → ℝ) :
    (∑ j, |Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitStep E β k p j - (diagonalGibbsDist D hD E β).prob j|)
      ≤ (∑ i, |p i - (diagonalGibbsDist D hD E β).prob i|)
        + (D : ℝ) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitStep_defect_le E β k hD p

/-- **Error budget**: the step budget for reaching precision `ε`. -/
theorem s2_fair_bit_error_budget {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ) (hD : 0 < D)
    (δ₀ ε : ℝ) (n : ℕ) (p : Fin D → ℝ)
    (hδ : (∑ i, |p i - (diagonalGibbsDist D hD E β).prob i|) ≤ δ₀)
    (hbudget : (n : ℝ) * ((D : ℝ) * Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k) ≤ ε - δ₀) :
    (∑ j, |Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitEvolve E β k n p j - (diagonalGibbsDist D hD E β).prob j|) ≤ ε :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitEvolve_error_budget E β k hD δ₀ ε n p hδ hbudget

/-! ## Consumers: the bridge to the exact thermal kernel -/

/-- **The bridge**: the binary-rational kernel deviates from the exact thermal
kernel by at most `2^{-k}/D`. -/
theorem s2_fair_bit_close_thermal_kernel {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (k : ℕ)
    (hD : 0 < D) (i j : Fin D) (hij : i ≠ j) :
    |Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel E β k i j - thermalKernel D E β i j| ≤ Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitGrid k / (D : ℝ) :=
  Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_close_thermalKernel E β k hD i j hij

#print axioms Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_approxStationary
#print axioms Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_minorization
#print axioms Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitEvolve_error_budget
#print axioms Qatlib.Papers.QMetropolis11.GibbsMixing.StageBGIBBSMETROPOLIS.fairBitKernel_close_thermalKernel
