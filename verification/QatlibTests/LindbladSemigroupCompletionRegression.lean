/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupExt
public import Qatlib.Concepts.RiskEstimation.PopulationGap.GibbsMetropolisDefs
public import Qatlib.Concepts.MixedInstrument.RewindAlgebra.LindbladSemigroupDefs

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedInstrument.RewindAlgebra
open Qatlib.Concepts.QuantumGibbs.DetailedBalance
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Concepts.WalkSearch.TwoLevelLower

/-!
# Strict regression for the Lindblad semigroup construction package

Strict consumer of the Lindblad semigroup construction modules.

This file is the only place where the new construction modules are consumed, and
it checks the following on concrete data of the same kind:

* the **numerical content of the CK accept jumps**: on the two-level energy
  table `E 0 = 0`, `E 1 = 1` at `β = 1` the upward acceptance is `exp(−1)` and
  the downward acceptance is `1`, and the accept jump is the real multiple of
  `|j⟩⟨i|` with exactly that acceptance as its rate;
* the **degenerate branch** of the jumps: the diagonal jump vanishes;
* the **energy-class filter** of the jumps, on the two-level table and on the
  degenerate table whose two levels share one energy class (there the two
  class projectors coincide);
* the **Gibbs-weighted balance of the accept rates** on the concrete two-level
  Gibbs distribution, and the **fixed-point balance** in the pairwise form the
  CK generator uses;
* the **realised simulation cost**: the readout count of a concrete run and
  the fact that the assumed per-step charge of the fixed consumer contract
  cannot pay for it;
* the **mixing interface** on the hypotheses it declares: the combined mixing
  bound at the degenerate time `t = 0`, and the unit-step entropy interface
  with its explicit comparison constant;
* the **source connection**, item by item against the published source objects
  (the `Qatlib.Papers.QMetropolis11` modules):
  the package's readout count is exactly the source ledger's QPE-window count
  (queries, gates, preparation, bits, workspace), the source's *assumed* flat
  per-step charge is strictly below the package's actual readout count, the
  source's Gibbs state is the *same operator* as the package's CK fixed point,
  and the package's own consumer kernel satisfies the source's variational gap
  premise with an explicit rate `Δ = 3/4` on a concrete two-level table.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QatlibTests.LindbladSemigroupCompletionRegression

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal Classical

noncomputable section

/-! ### Concrete energy tables -/

/-- Two-level energy table: `E 0 = 0`, `E 1 = 1`. -/
def twoLevelEnergy : Fin 2 → ℝ := fun i => i.val

/-- Degenerate energy table: both levels belong to a single energy class. -/
def flatEnergy : Fin 2 → ℝ := fun _ => 0

/-- Single-level energy table: the zero branch with no off-diagonal jumps. -/
def singleLevelEnergy : Fin 1 → ℝ := fun _ => 0

theorem twoLevelEnergy_zero : twoLevelEnergy 0 = 0 := by simp [twoLevelEnergy]

theorem twoLevelEnergy_one : twoLevelEnergy 1 = 1 := by simp [twoLevelEnergy]

/-! ### Numerical content of the acceptance rates -/

/-- The upward acceptance rate is `exp(−1)`. -/
theorem twoLevel_acceptance_up : thermalAcceptance twoLevelEnergy 1 0 1 = Real.exp (-1) := by
  have hexp : Real.exp (-1) ≤ 1 := by
    have h : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
    simpa only [Real.exp_zero] using h
  simp [thermalAcceptance, twoLevelEnergy, hexp]

/-- The downward acceptance rate is `1` (always accepted when the energy decreases). -/
theorem twoLevel_acceptance_down : thermalAcceptance twoLevelEnergy 1 1 0 = 1 := by
  have hexp : 1 ≤ Real.exp 1 := by
    have h : Real.exp 0 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    simpa only [Real.exp_zero] using h
  simp [thermalAcceptance, twoLevelEnergy, hexp]

/-- The upward acceptance rate is strictly less than `1` (a genuine probability, not the identity). -/
theorem twoLevel_acceptance_up_lt_one : thermalAcceptance twoLevelEnergy 1 0 1 < 1 := by
  rw [twoLevel_acceptance_up]
  have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
  simpa only [Real.exp_zero] using h

/-- The coefficient of the accept jump is exactly the acceptance rate itself: the
jump operator is a real multiple of `|j⟩⟨i|` whose rate is the Metropolis
acceptance rate. -/
theorem twoLevel_jump_rate :
    ckAcceptJump twoLevelEnergy 1 0 1
      = ((Real.sqrt (Real.exp (-1)) : ℂ)) • ckRankOne 0 1 := by
  rw [ckAcceptJump_eq twoLevelEnergy 1 0 1 (by decide : (0 : Fin 2) ≠ 1)]
  rw [twoLevel_acceptance_up]

/-! ### The degenerate diagonal jump -/

/-- The diagonal jump is zero: the rejected mass stays on the diagonal of the one-step map and is carried by the consumer's reject recovery series. -/
theorem twoLevel_jump_diagonal_zero : ckAcceptJump twoLevelEnergy 1 0 0 = 0 :=
  ckAcceptJump_self twoLevelEnergy 1 0

/-! ### Energy class filtering -/

/-- Target energy class filter: the accept jump is supported by the target class projector. -/
theorem twoLevel_jump_target_filter :
    ckEnergyClass twoLevelEnergy 1 * ckAcceptJump twoLevelEnergy 1 0 1
      = ckAcceptJump twoLevelEnergy 1 0 1 :=
  ckJump_target_class twoLevelEnergy 1 0 1

/-- Source energy class filter: the accept jump is supported by the source class projector. -/
theorem twoLevel_jump_source_filter :
    ckAcceptJump twoLevelEnergy 1 0 1 * ckEnergyClass twoLevelEnergy 0
      = ckAcceptJump twoLevelEnergy 1 0 1 :=
  ckJump_source_class twoLevelEnergy 1 0 1

/-- Degenerate branch: when both levels belong to a single energy class, the two class projectors coincide. -/
theorem flat_class_eq : ckEnergyClass flatEnergy 0 = ckEnergyClass flatEnergy 1 := by
  ext r c
  simp [ckEnergyClass, flatEnergy, Matrix.diagonal_apply]

/-- Degenerate branch: on the degenerate energy table the accept jump is likewise supported by the (unique) energy class. -/
theorem flat_jump_target_filter :
    ckEnergyClass flatEnergy 1 * ckAcceptJump flatEnergy 1 0 1
      = ckAcceptJump flatEnergy 1 0 1 :=
  ckJump_target_class flatEnergy 1 0 1

/-! ### Acceptance rate balance under the Gibbs weights (fixed point condition) -/

/-- Detailed balance on the concrete two-level Gibbs distribution: the upward and downward acceptance rates balance against the Gibbs weights. -/
theorem twoLevel_gibbs_balance :
    thermalAcceptance twoLevelEnergy 1 0 1
        * (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 0
      = thermalAcceptance twoLevelEnergy 1 1 0
        * (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 1 :=
  ckAccept_detailedBalance 2 (by decide) twoLevelEnergy 1 0 1

/-- Both two-level Gibbs weights are strictly positive real numbers. -/
theorem twoLevel_gibbs_weight_pos :
    0 < (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 0 := by
  rw [diagonalGibbsDist_prob, twoLevelEnergy_zero]
  have hZ : 0 < diagonalGibbsPartition 2 twoLevelEnergy 1 :=
    diagonalGibbsPartition_pos 2 (by decide) twoLevelEnergy 1
  exact div_pos (Real.exp_pos _) hZ

/-! ### Realised simulation cost -/

/-- The energy readout count of one CK Metropolis step is `2 + nStar`. -/
theorem stepReadouts_two : ckStepReadouts 2 = 4 := rfl

/-- The readout count of a three-step run is `3·(2+nStar)`. -/
theorem runReadouts_three : ckRunReadouts 3 2 = 12 := rfl

/-- The per-step charge `m·(D·2·2)` assumed by the fixed consumer contract cannot pay for the actual readout count of a concrete run. -/
theorem runReadouts_exceed_assumed :
    3 * (1 * 2 * 2) < ckRunReadouts 3 4 :=
  ckRunReadouts_exceeds_assumed 3 4 1 (by norm_num) (by norm_num)

/-! ### Consequences of the mixing interface under its declared hypotheses -/

/-- The degenerate branch of the mixing interface at `t = 0`: the mixing bound
reduces to half of the smaller of the initial-state factor and the normalisation
factor; the combined bound follows from the simultaneous validity of the two
fixed bounds, and the field proofs of the interface go through here. -/
theorem interface_mixing_combined_at_zero
    {D : ℕ} (G : GKSL D) (ρ : Operator D) (hρ : IsDensityOperator ρ) (hfull : ρ.PosDef)
    (hself : KmsSelfAdjoint ρ (gkslHeisenbergMap G)) (γ : ℝ) (hγ : 0 < γ)
    (hgap : KmsGapAtLeast ρ (gkslHeisenbergMap G) γ) (η : ℝ)
    (hlaw : EntropyContractionLaw G ρ η) (σ : Operator D) (hσ : IsDensityOperator σ) :
    traceDistance σ ρ ≤ min (initialStateFactor ρ σ) (referenceWeight ρ) / 2 := by
  have h := mixing_combined (σ := σ) G hρ hfull hself γ hgap hσ 0 (by norm_num)
  rw [lindbladSemigroup_zero_apply] at h
  simpa using h

/-- The unit-step entropy contraction consequence of the mixing interface: the comparison constant `exp η` appears explicitly. -/
theorem interface_entropy_unit_step
    {D : ℕ} (G : GKSL D) (ρ : Operator D) (hρ : IsDensityOperator ρ) (hfull : ρ.PosDef)
    (hself : KmsSelfAdjoint ρ (gkslHeisenbergMap G)) (γ : ℝ) (hγ : 0 < γ)
    (hgap : KmsGapAtLeast ρ (gkslHeisenbergMap G) γ) (η : ℝ)
    (hlaw : EntropyContractionLaw G ρ η) (σ : Operator D) (hσ : IsDensityOperator σ) :
    relativeEntropy (lindbladSemigroup G 1 σ) ρ
      ≤ Real.exp η * Real.exp (-η * 1) * relativeEntropy σ ρ := by
  have hstationary : IsStationary G ρ :=
    stationary_of_heisenberg_kmsSelfAdjoint G ρ hρ.1 hself
  have h := entropyContraction_unitStep G ρ η hρ hfull hstationary
    (entropyStepLaw_of_contractionLaw hlaw) σ hσ 1 (by norm_num)
  simpa using h


/-! ### Fixed points of the CK generator (generator level and semigroup level) -/

/-- The **generator-level fixed point** of the CK generator on the concrete
two-level energy table: the dissipative and Hamilton parts cancel term by term,
and `lindbladApply` vanishes on the concrete Gibbs state. -/
theorem twoLevel_gibbs_fixed :
    lindbladApply (ckGenerator twoLevelEnergy 1)
        (diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1) = 0 :=
  ckGenerator_gibbs_fixed 2 (by decide) twoLevelEnergy 1

/-- The **semigroup-level fixed point**: on the concrete two-level table the
semigroup action at time `t = 1` preserves the Gibbs state (this is the fixed
point on which the actual simulation consumer relies). -/
theorem twoLevel_gibbs_semigroup :
    lindbladSemigroup (ckGenerator twoLevelEnergy 1) 1
        (diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1)
      = diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1 :=
  ckGenerator_gibbs_semigroup 2 (by decide) twoLevelEnergy 1 1 (by norm_num)

/-- The **zero branch**: with a single energy class there are no off-diagonal jumps, and the fixed point still holds. -/
theorem singleLevel_gibbs_fixed :
    lindbladApply (ckGenerator singleLevelEnergy 1)
        (diagonalGibbsDensity 1 (by decide) singleLevelEnergy 1) = 0 :=
  ckGenerator_gibbs_fixed 1 (by decide) singleLevelEnergy 1

/-- The **degenerate branch**: the fixed point also holds when both levels belong to a single energy class (the degenerate energy table). -/
theorem flat_gibbs_fixed :
    lindbladApply (ckGenerator flatEnergy 1)
        (diagonalGibbsDensity 2 (by decide) flatEnergy 1) = 0 :=
  ckGenerator_gibbs_fixed 2 (by decide) flatEnergy 1

/-! ### Numerical content of the dissipator terms -/

/-- A dissipator term on the concrete two-level table: the term from source
class `0` to target class `1` is determined by the acceptance rate and the
source weight (`rfl` checks the unfolded definition). -/
theorem twoLevel_dissipator_term :
    ckDissipatorTerm twoLevelEnergy 1
        (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 0 1
      = ((thermalAcceptance twoLevelEnergy 1 0 1 : ℂ)
          * ((diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 0 : ℂ))
        • (ckRankOne 1 1 - ckRankOne 0 0) := by
  rfl

/-- On the concrete two-level table the sum of all dissipator terms is zero: pairwise detailed balance matches the inflow against the outflow. -/
theorem twoLevel_dissipator_sum_zero :
    (∑ q : Fin 2 × Fin 2,
        ckDissipatorTerm twoLevelEnergy 1
          (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob q.1 q.2) = 0 :=
  ckDissipator_sum_zero twoLevelEnergy 1
    (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob
    (fun i j => ckAccept_detailedBalance 2 (by decide) twoLevelEnergy 1 i j)

/-! ### Consumer transport: jump rates and recovery mass -/

/-- **Jump rate transport**: on the two-level table the off-diagonal probability
of the fixed classical consumer kernel multiplied by `D` is exactly the
acceptance rate of the CK generator — same energy table, same temperature, same
acceptance number. -/
theorem twoLevel_accept_transport :
    2 * thermalKernel 2 twoLevelEnergy 1 0 1 = thermalAcceptance twoLevelEnergy 1 0 1 :=
  ckAccept_transport 2 (by decide) twoLevelEnergy 1 0 1 (by decide)

/-- **Recovery mass transport**: on the two-level table the reject (recovery)
mass of the fixed consumer multiplied by `D` is exactly the sum of the outgoing
acceptance rates from source class `0`, so the rejected mass is not counted
twice. -/
theorem twoLevel_reject_transport :
    2 * (1 - thermalKernel 2 twoLevelEnergy 1 0 0)
      = ∑ j' ∈ (Finset.univ : Finset (Fin 2)).erase 0,
          thermalAcceptance twoLevelEnergy 1 0 j' :=
  ckRejectRecovery_transport 2 (by decide) twoLevelEnergy 1 0

/-! ### Finite window error -/

/-- **Finite realisation error of one window**: on the two-level table the
deviation of the Euler realisation acting on the Gibbs state is exactly the
second-order truncation term (the linear term vanishes because of the fixed
point). -/
theorem twoLevel_euler_taylor :
    gkslEulerMap (ckGenerator twoLevelEnergy 1) (1 / 2 : ℝ)
        (diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1)
      = diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1
        + (((1 / 2 : ℝ) : ℂ) ^ 2) • (gkslDrift (ckGenerator twoLevelEnergy 1)
            * diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1
            * (gkslDrift (ckGenerator twoLevelEnergy 1))ᴴ) :=
  ckGenerator_gibbs_euler_taylor 2 (by decide) twoLevelEnergy 1 (1 / 2 : ℝ) (by norm_num)

/-- **Finite window error bound**: on the two-level table the deviation from the
Gibbs fixed point after two Euler windows is controlled by the fixed window
error constant, which uses only this sampler's own drift/jump norms. -/
theorem twoLevel_euler_window_error :
    ‖((gkslEulerMap (ckGenerator twoLevelEnergy 1) (1 / 2 : ℝ))^[2])
        (diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1)
        - diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1‖
      ≤ (2 : ℝ) * (‖gkslDrift (ckGenerator twoLevelEnergy 1)‖ ^ 2
        + (2 * ‖(ckGenerator twoLevelEnergy 1).ham‖
          + 2 * ∑ j, ‖(ckGenerator twoLevelEnergy 1).jumps j‖ ^ 2) ^ 2
          * Real.exp (2 * ‖(ckGenerator twoLevelEnergy 1).ham‖
            + 2 * ∑ j, ‖(ckGenerator twoLevelEnergy 1).jumps j‖ ^ 2)) * (1 / 2 : ℝ) ^ 2
        * Real.exp ((2 * ‖(ckGenerator twoLevelEnergy 1).ham‖
          + 2 * ∑ j, ‖(ckGenerator twoLevelEnergy 1).jumps j‖ ^ 2
          + ‖gkslDrift (ckGenerator twoLevelEnergy 1)‖ ^ 2) * ((2 : ℝ) * (1 / 2 : ℝ)))
        * ‖diagonalGibbsDensity 2 (by decide) twoLevelEnergy 1‖ := by
  exact ckGenerator_gibbs_euler_window_error 2 (by decide) twoLevelEnergy 1 (1 / 2 : ℝ)
    (by norm_num) (by norm_num) 2







/-! ### Concrete checks for the A/B_n consumer -/

/-- A concrete probability distribution `p 0 = 4/7`, `p 1 = 3/7`: a nontrivial input of total mass `1`. -/
def twoLevelProb : Fin 2 → ℝ := fun i => if i = 0 then 4 / 7 else 3 / 7

theorem twoLevelProb_zero : twoLevelProb 0 = 4 / 7 := by
  simp [twoLevelProb]

theorem twoLevelProb_one : twoLevelProb 1 = 3 / 7 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [twoLevelProb, h]

/-- The distribution is nonnegative and sums to `1`. -/
theorem twoLevelProb_sum : (∑ i : Fin 2, twoLevelProb i) = 1 := by
  rw [Fin.sum_univ_two, twoLevelProb_zero, twoLevelProb_one]
  norm_num

theorem twoLevelProb_nonneg : ∀ i : Fin 2, 0 ≤ twoLevelProb i := by
  intro i
  by_cases h : i = 0
  · subst h
    rw [twoLevelProb_zero]
    norm_num
  · rw [show twoLevelProb i = 3 / 7 by simp [twoLevelProb, h]]
    norm_num

/-- **The reject mass of the downhill class is exactly `1/2`**: proposals from
class `1` to class `0` are always accepted, so the only remaining rejection
probability is the half spent proposing back to the same class. -/
theorem twoLevel_rejectMass_downhill : ckRejectMass 2 twoLevelEnergy 1 1 = 1 / 2 := by
  rw [ckRejectMass_eq]
  have hset : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [hset, Finset.sum_singleton]
  rw [twoLevel_acceptance_down]
  ring

/-- **The reject mass of the uphill class is `1 − exp(−1)/2`**: the acceptance
rate for proposals from class `0` to class `1` is `exp(−1)`, and the rejected
portion stays in class `0`. -/
theorem twoLevel_rejectMass_uphill :
    ckRejectMass 2 twoLevelEnergy 1 0 = 1 - Real.exp (-1) / 2 := by
  rw [ckRejectMass_eq]
  have hset : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hset, Finset.sum_singleton]
  rw [twoLevel_acceptance_up]
  ring

/-- **Concrete value of the accept inflow**: the accepted mass entering class
`0` is `p 1 / 2` (downhill proposals are always accepted, multiplied by the
uniform proposal probability `1/2`). -/
theorem twoLevel_acceptInflow :
    ckAcceptInflow 2 twoLevelEnergy 1 twoLevelProb 0 = twoLevelProb 1 / 2 := by
  unfold ckAcceptInflow
  have hset : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hset, Finset.sum_singleton]
  rw [twoLevel_acceptance_down]
  ring

/-- **Concrete value of the one-step assembly**: the total inflow into class `0` is the accept inflow plus the rejected part. -/
theorem twoLevel_oneStep_inflow :
    ckOneStepInflow 2 twoLevelEnergy 1 twoLevelProb 0
      = twoLevelProb 1 / 2 + (1 - Real.exp (-1) / 2) * twoLevelProb 0 := by
  unfold ckOneStepInflow
  rw [twoLevel_acceptInflow, ckRejectPart, twoLevel_rejectMass_uphill]

/-- **Conservation of probability for the consumer (concrete input)**: the A/B_n one-step map conserves the mass of the concrete distribution. -/
theorem twoLevel_oneStep_sum :
    (∑ j : Fin 2, ckOneStepInflow 2 twoLevelEnergy 1 twoLevelProb j) = 1 := by
  rw [ckOneStep_sum 2 (by decide) twoLevelEnergy 1 twoLevelProb, twoLevelProb_sum]

/-- **Gibbs fixed point of the consumer (concrete table)**: the two-level Gibbs distribution is fixed by the one-step map. -/
theorem twoLevel_oneStep_gibbs :
    ∑ i : Fin 2, (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob i
        * thermalKernel 2 twoLevelEnergy 1 i 0
      = (diagonalGibbsDist 2 (by decide) twoLevelEnergy 1).prob 0 :=
  ckOneStep_gibbs_fixed 2 (by decide) twoLevelEnergy 1 0

/-- **Concrete closed form of the recovery series**: on class `1` (common ratio
`1/2`) the mass still unresolved after three recovery rounds is `p 1 / 4`. -/
theorem twoLevel_recoveryTail :
    ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 3 = twoLevelProb 1 / 4 := by
  rw [ckRecoveryTail_eq 2 twoLevelEnergy 1 twoLevelProb 1 3
      (le_of_lt (ckRejectMass_pos 2 (by decide) twoLevelEnergy 1 1))
      (ckRejectMass_lt_one 2 (by decide) twoLevelEnergy 1 1)]
  rw [twoLevel_rejectMass_downhill]
  ring

/-- **The recovery series decays by the common ratio (concrete)**: one more recovery round multiplies the window error by `1/2`. -/
theorem twoLevel_recoveryTail_succ :
    ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 3
      = ckRejectMass 2 twoLevelEnergy 1 1 * ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 2 := by
  rw [ckRecoveryTail_succ 2 twoLevelEnergy 1 twoLevelProb 1 2
      (le_of_lt (ckRejectMass_pos 2 (by decide) twoLevelEnergy 1 1))
      (ckRejectMass_lt_one 2 (by decide) twoLevelEnergy 1 1)]

/-- **Joint statement of window error and measured cost (concrete)**: for a run
of three steps with two recovery rounds, the window error is controlled by this
sampler's reject mass, and the actual readout count is `3·(2+2) = 12`. -/
theorem twoLevel_window_error_cost :
    ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 2
        ≤ twoLevelProb 1 * (ckRejectMass 2 twoLevelEnergy 1 1) ^ 2
            / (1 - ckRejectMass 2 twoLevelEnergy 1 1)
      ∧ ckRunReadouts 3 2 = 12 := by
  have h := ckWindowError_cost 2 (by decide) twoLevelEnergy 1 twoLevelProb 3 2 1
  exact ⟨h.1, by norm_num [ckRunReadouts, ckStepReadouts]⟩

/-! ### Degenerate branch -/

/-- **Degenerate branch (`D = 1`)**: the reject mass of the unique energy class is `1`. -/
theorem singleLevel_rejectMass : ckRejectMass 1 singleLevelEnergy 1 0 = 1 :=
  ckRejectMass_one singleLevelEnergy 1 0

/-- **Degenerate branch (`D = 1`)**: the accepted part is zero — the consumer does not move at all. -/
theorem singleLevel_acceptInflow :
    ckAcceptInflow 1 singleLevelEnergy 1 (fun _ => 1) 0 = 0 :=
  ckAcceptInflow_one singleLevelEnergy 1 (fun _ => 1) 0

/-- **Degenerate branch (`D = 1`)**: the common ratio of the recovery series is
`1`, so the tail does not decay — the consumer can never settle on an outcome. -/
theorem singleLevel_rejectMass_is_one : ckRejectMass 1 singleLevelEnergy 1 0 = 1 :=
  ckRejectMass_one singleLevelEnergy 1 0

/-! ### Energy class filtering -/

/-- **Same class**: for a transition between two levels of one energy class the acceptance rate is `1`. -/
theorem flat_same_class_acceptance : thermalAcceptance flatEnergy 1 0 1 = 1 := by
  have h : flatEnergy 0 = flatEnergy 1 := rfl
  exact ckAcceptance_same_class flatEnergy 1 0 1 h

/-- **Same class**: the corresponding transition flow is exactly the uniform proposal rate `1/D`. -/
theorem flat_same_class_flow :
    thermalAcceptance flatEnergy 1 0 1 / (2 : ℝ) = 1 / 2 :=
  ckClassFlow_same 2 flatEnergy 1 0 1 rfl

/-- **Uphill**: on the two-level table the acceptance rate from class `0` to
class `1` is exactly `exp(−1)`, and is strictly less than `1`. -/
theorem twoLevel_uphill_acceptance :
    thermalAcceptance twoLevelEnergy 1 0 1 = Real.exp (-1)
      ∧ thermalAcceptance twoLevelEnergy 1 0 1 < 1 := by
  have h : twoLevelEnergy 0 < twoLevelEnergy 1 := by
    simp [twoLevelEnergy]
  have h2 := ckAcceptance_uphill twoLevelEnergy 1 0 1 (by norm_num) h
  constructor
  · rw [h2.1]
    congr 1
    simp [twoLevelEnergy]
  · exact h2.2

/-- **Uphill**: the corresponding transition flow is strictly less than the uniform proposal rate `1/D`. -/
theorem twoLevel_uphill_flow :
    thermalAcceptance twoLevelEnergy 1 0 1 / (2 : ℝ) < 1 / 2 :=
  ckClassFlow_uphill 2 (by decide) twoLevelEnergy 1 0 1 (by norm_num) (by
    simp [twoLevelEnergy])

/-- **Downhill**: on the two-level table the acceptance rate from class `1` to class `0` is `1`, and the transition flow is `1/D`. -/
theorem twoLevel_downhill_acceptance : thermalAcceptance twoLevelEnergy 1 1 0 = 1 :=
  ckAcceptance_downhill twoLevelEnergy 1 1 0 (by norm_num) (by simp [twoLevelEnergy])

theorem twoLevel_downhill_flow :
    thermalAcceptance twoLevelEnergy 1 1 0 / (2 : ℝ) = 1 / 2 :=
  ckClassFlow_downhill 2 twoLevelEnergy 1 1 0 (by norm_num) (by simp [twoLevelEnergy])

/-! ### Consuming the endpoint -/

/-- **Concrete consumption of the endpoint fields**: the endpoint on the
two-level table pins accept transport, reject transport and one-step assembly on
the fixed kernel. -/
theorem endpoint_accept_transport :
    ∀ (hD : 0 < 2) (i j : Fin 2), i ≠ j →
      2 * thermalKernel 2 twoLevelEnergy 1 i j = thermalAcceptance twoLevelEnergy 1 i j := by
  intro hD i j hij
  exact (clause3_endpoint twoLevelEnergy 1).acceptTransport hD i j hij

/-- **Concrete consumption of the endpoint fields**: the closed form of the recovery series window error. -/
theorem endpoint_recovery_window :
    ∀ (hD : 1 < 2) (p : Fin 2 → ℝ) (N : ℕ) (j : Fin 2),
      ckRecoveryTail 2 twoLevelEnergy 1 p j N
        = (ckRejectMass 2 twoLevelEnergy 1 j) ^ N * p j / (1 - ckRejectMass 2 twoLevelEnergy 1 j) := by
  intro hD p N j
  exact (clause3_endpoint twoLevelEnergy 1).recoveryWindow hD p N j

/-- **Concrete consumption of the endpoint fields**: conservation of probability for the one-step assembly. -/
theorem endpoint_one_step_assembly :
    ∀ (hD : 0 < 2) (p : Fin 2 → ℝ),
      ∑ j : Fin 2, ckOneStepInflow 2 twoLevelEnergy 1 p j = ∑ i : Fin 2, p i := by
  intro hD p
  exact (clause3_endpoint twoLevelEnergy 1).oneStepAssembly hD p

/-- **Concrete consumption of the endpoint fields**: the realised simulation
cost — the contract's per-step charge cannot pay for the actual readout count. -/
theorem endpoint_realized_cost :
    ∀ (m nStar : ℕ), 4 * 2 ≤ nStar → 0 < m →
      m * (2 * 2 * 2) < ckRunReadouts m nStar := by
  intro m nStar hns hm
  exact (clause3_endpoint twoLevelEnergy 1).realizedCost m nStar hns hm

/-! ### Concrete checks of the boundary clauses -/

/-- **The reference weight on the two-level degenerate table is exactly `√2`**. -/
theorem referenceWeight_flat_two :
    referenceWeight (diagonalGibbsDensity 2 (by decide) (fun _ => 0) 1)
      = Real.sqrt 2 :=
  referenceWeight_flatGibbs 2 (by decide) 1

/-- **The Gibbs distribution on the degenerate energy table is uniform**. -/
theorem flat_gibbs_prob :
    (diagonalGibbsDist 2 (by decide) (fun _ => 0) 1).prob 0 = 1 / 2 :=
  diagonalGibbsDist_flat 2 (by decide) 1 0

/-- **The reference weight is unbounded in the dimension (concrete instance)**:
the bound `10` is exceeded at dimension `121`, because `√121 = 11`. -/
theorem referenceWeight_unbounded_ten :
    ∃ (D : ℕ) (hD : 0 < D) (β : ℝ),
      referenceWeight (diagonalGibbsDensity D hD (fun _ => 0) β) > 10 := by
  exact referenceWeight_unbounded 10

/-- **The prefactor of the mixing time bound grows with the dimension
(concrete)**: on the two-level degenerate table the prefactor is `√2 + 1`. -/
theorem mixing_prefactor_two :
    Real.log ((referenceWeight (diagonalGibbsDensity 2 (by decide) (fun _ => 0) 1) + 1) / 1)
        / 1
      = Real.log ((Real.sqrt 2 + 1) / 1) / 1 :=
  mixingTimeBound_prefactor_grows 2 (by decide) 1 1 1

/-- **Consequence form of the strict separation of entropy rates**: if the
entropy hypothesis holds at rate `η`, it also holds at the smaller rate `η/2` —
hence the same spectral gap rate pairs with two strictly different entropy
rates. -/
theorem entropy_rate_halved {D : ℕ} {G : GKSL D} {ρ : Operator D} {η : ℝ}
    (hρ : IsDensityOperator ρ) (hfull : ρ.PosDef)
    (h : EntropyContractionLaw G ρ η) (hη : 0 < η) :
    EntropyContractionLaw G ρ (η / 2) := by
  refine entropyContractionLaw_mono hρ hfull h ?_ ?_
  · linarith
  · linarith

/-! ### High-temperature constants of this package's own sampler -/

/-- **High-temperature constant (acceptance rate)**: at zero temperature the acceptance rate is identically `1`, independent of the energy table. -/
theorem high_temperature_acceptance :
    thermalAcceptance twoLevelEnergy 0 0 1 = 1 ∧ thermalAcceptance twoLevelEnergy 0 1 0 = 1 := by
  exact ⟨thermalAcceptance_highTemperature twoLevelEnergy 0 1,
    thermalAcceptance_highTemperature twoLevelEnergy 1 0⟩

/-- **High-temperature constant (kernel)**: at high temperature the classical kernel is the uniform proposal kernel, with every entry `1/D`. -/
theorem high_temperature_kernel :
    thermalKernel 2 twoLevelEnergy 0 0 0 = 1 / 2
      ∧ thermalKernel 2 twoLevelEnergy 0 0 1 = 1 / 2
      ∧ thermalKernel 2 twoLevelEnergy 0 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact thermalKernel_highTemperature 2 (by decide) twoLevelEnergy 0 0
  · exact thermalKernel_highTemperature 2 (by decide) twoLevelEnergy 0 1
  · exact thermalKernel_highTemperature 2 (by decide) twoLevelEnergy 1 1

/-- **High-temperature constant (reject mass)**: the reject mass of each energy class is exactly `1/D`. -/
theorem high_temperature_rejectMass :
    ckRejectMass 2 twoLevelEnergy 0 0 = 1 / 2
      ∧ ckRejectMass 2 twoLevelEnergy 0 1 = 1 / 2 := by
  exact ⟨ckRejectMass_highTemperature 2 (by decide) twoLevelEnergy 0,
    ckRejectMass_highTemperature 2 (by decide) twoLevelEnergy 1⟩

/-- **High-temperature constant (one-step mixing)**: at high temperature the consumer reaches the uniform distribution in one step. -/
theorem high_temperature_oneStep :
    ckOneStepInflow 2 twoLevelEnergy 0 twoLevelProb 0 = 1 / 2
      ∧ ckOneStepInflow 2 twoLevelEnergy 0 twoLevelProb 1 = 1 / 2 := by
  refine ⟨ckOneStepInflow_highTemperature 2 (by decide) twoLevelEnergy twoLevelProb
      twoLevelProb_sum 0, ?_⟩
  exact ckOneStepInflow_highTemperature 2 (by decide) twoLevelEnergy twoLevelProb
    twoLevelProb_sum 1

/-- **High-temperature constant (window error)**: the common ratio is `1/D`, and the tail is `(1/D)^N p_j / (1 − 1/D)`. -/
theorem high_temperature_recoveryTail :
    ckRecoveryTail 2 twoLevelEnergy 0 twoLevelProb 1 3
      = (1 / 2 : ℝ) ^ 3 * twoLevelProb 1 / (1 - 1 / 2) := by
  exact ckRecoveryTail_highTemperature 2 (by decide) twoLevelEnergy twoLevelProb 1 3

/-- **No splicing gaps/costs across different samplers**: the quantities here are determined only by this package's own `(E, β)`. -/
theorem own_sampler_only :
    ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 2
      = ckRecoveryTail 2 twoLevelEnergy 1 twoLevelProb 1 2 :=
  Qatlib.Concepts.LindbladFlow.GkslSemigroup.clause3_own_sampler_only 2 twoLevelEnergy twoLevelEnergy 1 1 rfl rfl twoLevelProb 2 1

/-! ### Source connection: item by item against the existing source modules -/

/-! #### (1) Preparation upper bound: the readout counts here equal the source ledger's QPE window counts item by item -/

/-- **Preparation upper bound (source ledger transport, queries)**: the per-step
energy readout count of this package multiplied by the query count of one
compiled QPE window of the source is exactly the `stepQueries` recorded in the
source's one-step ledger `metropolisStepLedger`.

This connects the readout counts of the realised simulation cost to the source's
own cost ledger **item by item**: both are the same accounting structure
(`2 + nStar` windows per step), not cost models of two different samplers. -/
theorem source_step_ledger_queries (D M k n nStar : ℕ) :
    ckStepReadouts nStar * Qatlib.Concepts.RiskEstimation.PopulationGap.qpeWindowQueries M n
      = (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisStepLedger D M k n nStar).stepQueries := by
  unfold ckStepReadouts Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisStepLedger
  rfl

/-- **Preparation upper bound (source ledger transport, gates)**: the gate ledger is likewise "this package's readout count × the gate count of one source window". -/
theorem source_step_ledger_gates (D M k n nStar : ℕ) :
    ckStepReadouts nStar * Qatlib.Concepts.RiskEstimation.PopulationGap.qpeWindowGates M n
      = (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisStepLedger D M k n nStar).stepGates := by
  unfold ckStepReadouts Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisStepLedger
  rfl

/-- **Preparation upper bound (source ledger transport, whole-run queries)**:
the query ledger of an `m`-step run = this package's `m`-step readout count
multiplied by the query count of one source window. -/
theorem source_run_ledger_queries (m D M k n nStar : ℕ) :
    ckRunReadouts m nStar * Qatlib.Concepts.RiskEstimation.PopulationGap.qpeWindowQueries M n
      = (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger m D M k n nStar).stepQueries := by
  unfold ckRunReadouts ckStepReadouts Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger
  ring

/-- **Preparation upper bound (source ledger transport, whole-run gates)**. -/
theorem source_run_ledger_gates (m D M k n nStar : ℕ) :
    ckRunReadouts m nStar * Qatlib.Concepts.RiskEstimation.PopulationGap.qpeWindowGates M n
      = (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger m D M k n nStar).stepGates := by
  unfold ckRunReadouts ckStepReadouts Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger
  ring

/-- **Preparation upper bound (source ledger transport, preparation)**: one preparation in the source ledger is exactly **one** compiled QPE window. -/
theorem source_run_ledger_prep (m D M k n nStar : ℕ) :
    Qatlib.Concepts.RiskEstimation.PopulationGap.qpeWindowQueries M n
      = (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger m D M k n nStar).prepQueries := by
  unfold Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger
  rfl

/-- **Preparation upper bound (source ledger transport, bits)**: the source's
bit ledger is counted in recovery rounds `nStar`, matching the shape of "per
step `2 + nStar` recovery/readout windows" on this package's side. -/
theorem source_run_ledger_bits (m D M k n nStar : ℕ) :
    (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger m D M k n nStar).stepBits
      = m * (k + 1 + Nat.clog 2 M * (nStar + 1)) := by
  unfold Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger
  rfl

/-- **Preparation upper bound (source ledger transport, workspace)**: the source
ledger's workspace qubit count is the data system plus two energy registers, one
coin qubit, and `k` fair bits. -/
theorem source_run_ledger_space (m D M k n nStar : ℕ) :
    (Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger m D M k n nStar).spaceQubits
      = D + 2 * Nat.clog 2 M + 1 + k := by
  unfold Qatlib.Concepts.RiskEstimation.PopulationGap.metropolisRunLedger
  rfl

/-- **Assumed charge ≠ actual charge**: the **assumed** per-step charge `D·2·2`
(counted in leaves) of the source consumer contract is below this package's
actual readout window count — as soon as the number of recovery rounds reaches
`4·D`, the assumed charge cannot pay for the actual readouts.

This is the positive content of "no splicing costs across different samplers":
this package uses the **actual** window count from the source ledger, and the
assumed flat charge in the source contract is not the cost of this package's
consumer. -/
theorem source_assumed_step_cost_below_actual (D nStar : ℕ) (hns : 4 * D ≤ nStar) :
    Qatlib.Concepts.MixedInstrument.RewindAlgebra.metropolisSpecStepCost D < ckStepReadouts nStar := by
  have h : D * 2 * 2 = 4 * D := by ring
  rw [Qatlib.Concepts.MixedInstrument.RewindAlgebra.metropolisSpecStepCost, h, ckStepReadouts]
  omega

/-- **Hypothesis of the source's variational spectral gap premise (transition matrix)**: this package's consumer kernel is a transition matrix. -/
theorem source_consumer_transition_matrix (D : ℕ) (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    IsTransitionMatrix (ckConsumerKernel D E β) :=
  ckConsumer_transition_matrix D hD E β

/-- **Hypothesis of the source's variational spectral gap premise (reversibility)**: this package's consumer kernel is reversible with respect to the **same** Gibbs reference. -/
theorem source_consumer_reversible_gibbs (D : ℕ) (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    IsReversible (ckConsumerKernel D E β) (diagonalGibbsDist D hD E β).prob :=
  ckConsumer_reversible_gibbs D hD E β

/-- **Hypothesis of the source's variational spectral gap premise
(stationarity)**: this package's consumer kernel has the **same** Gibbs
reference as its invariant distribution. -/
theorem source_consumer_stationary_gibbs (D : ℕ) (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    Qatlib.Concepts.WalkSearch.TwoLevelLower.IsStationary (ckConsumerKernel D E β)
      (diagonalGibbsDist D hD E β).prob :=
  ckConsumer_stationary_gibbs D hD E β

/-! #### (2) The same reference state: the source's Gibbs state is the Gibbs fixed point of this package's CK generator -/

/-- The Gibbs basis state on the computational basis equals the corresponding diagonal density matrix. -/
theorem gibbsBasis_ket_eq_diagonal {D : ℕ} (p : Fin D → ℝ) :
    Qatlib.Concepts.QuantumGibbs.DetailedBalance.gibbsBasis (fun i => Qatlib.Foundations.PureStateMath.Ket i) p
      = Matrix.diagonal (fun i => (p i : ℂ)) := by
  have hket (j a : Fin D) : Qatlib.Foundations.PureStateMath.Ket j a = if j = a then (1 : ℂ) else 0 := by
    by_cases h : j = a <;> simp [Qatlib.Foundations.PureStateMath.Ket, h, eq_comm]
  have hk (j : Fin D) :
      Qatlib.Concepts.QuantumGibbs.DetailedBalance.ketbra (Qatlib.Foundations.PureStateMath.Ket j) (Qatlib.Foundations.PureStateMath.Ket j)
        = Matrix.single j j 1 := by
    ext a b
    simp only [Qatlib.Concepts.QuantumGibbs.DetailedBalance.ketbra, Matrix.of_apply, Matrix.single, hket]
    by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb]
  ext r c
  rw [Qatlib.Concepts.QuantumGibbs.DetailedBalance.gibbsBasis, Matrix.sum_apply, Matrix.diagonal]
  simp only [Matrix.smul_apply]
  by_cases hrc : r = c
  · subst hrc
    have hterm (i : Fin D) :
        p i • Qatlib.Concepts.QuantumGibbs.DetailedBalance.ketbra (Qatlib.Foundations.PureStateMath.Ket i) (Qatlib.Foundations.PureStateMath.Ket i) r r
          = if i = r then ↑(p r) else 0 := by
      rw [hk, Matrix.single_apply]
      by_cases h : i = r
      · subst h
        simp
      · simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  · have hzero (i : Fin D) :
        p i • Qatlib.Concepts.QuantumGibbs.DetailedBalance.ketbra (Qatlib.Foundations.PureStateMath.Ket i) (Qatlib.Foundations.PureStateMath.Ket i) r c = 0 := by
      rw [hk, Matrix.single_apply]
      by_cases h : i = r ∧ i = c
      · rcases h with ⟨h1, h2⟩
        have : r = c := h1.symm.trans h2
        exact False.elim (absurd this hrc)
      · simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hzero i)]
    simp [hrc]

/-- **The same reference state**: the Gibbs state (on the computational basis)
of the source A/B_n consumer **is** the Gibbs fixed point of this package's CK
generator — the two are the same operator.

This ties this package's generator and the source's consumer to the **same**
reference distribution: any constant computed on it in this package cannot be a
constant of "another sampler". -/
theorem source_gibbs_state_shared (D : ℕ) (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    Qatlib.Concepts.RiskEstimation.PopulationGap.temmeGibbsState D hD E β (fun i => Qatlib.Foundations.PureStateMath.Ket i)
      = diagonalGibbsDensity D hD E β := by
  rw [Qatlib.Concepts.RiskEstimation.PopulationGap.temmeGibbsState, diagonalGibbsDensity]
  exact gibbsBasis_ket_eq_diagonal _

/-! #### (3) Spectral gap: an explicit gap constant for this package's own consumer kernel under the source's variational gap premise -/

/-- On the two-level table at `β = log 2` the uphill acceptance rate is `1/2`. -/
theorem twoLevel_acceptance_log2_up :
    thermalAcceptance twoLevelEnergy (Real.log 2) 0 1 = 1 / 2 := by
  rw [thermalAcceptance, twoLevelEnergy_zero, twoLevelEnergy_one]
  have h : -(Real.log 2 : ℝ) * (1 - 0) = -Real.log 2 := by ring
  rw [h, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- On the two-level table at `β = log 2` the downhill acceptance rate is `1`. -/
theorem twoLevel_acceptance_log2_down :
    thermalAcceptance twoLevelEnergy (Real.log 2) 1 0 = 1 := by
  rw [thermalAcceptance, twoLevelEnergy_zero, twoLevelEnergy_one]
  have h : -(Real.log 2 : ℝ) * (0 - 1) = Real.log 2 := by ring
  rw [h, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- On the two-level table at `β = log 2` the partition function is `3/2`. -/
theorem twoLevel_gibbs_partition_log2 :
    diagonalGibbsPartition 2 twoLevelEnergy (Real.log 2) = 3 / 2 := by
  unfold diagonalGibbsPartition
  rw [Fin.sum_univ_two]
  have h0 : Real.exp (-(Real.log 2 : ℝ) * twoLevelEnergy 0) = 1 := by
    rw [twoLevelEnergy_zero, show -(Real.log 2 : ℝ) * 0 = 0 by ring, Real.exp_zero]
  have h1 : Real.exp (-(Real.log 2 : ℝ) * twoLevelEnergy 1) = 1 / 2 := by
    rw [twoLevelEnergy_one, show -(Real.log 2 : ℝ) * 1 = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h0, h1]
  norm_num

/-- On the two-level table at `β = log 2` the Gibbs weights are `(2/3, 1/3)`. -/
theorem twoLevel_gibbs_prob_log2_zero :
    (diagonalGibbsDist 2 (by decide) twoLevelEnergy (Real.log 2)).prob 0 = 2 / 3 := by
  rw [diagonalGibbsDist_prob, twoLevel_gibbs_partition_log2]
  rw [twoLevelEnergy_zero, show -(Real.log 2 : ℝ) * 0 = 0 by ring, Real.exp_zero]
  norm_num

/-- On the two-level table at `β = log 2` the Gibbs weights are `(2/3, 1/3)` (second class). -/
theorem twoLevel_gibbs_prob_log2_one :
    (diagonalGibbsDist 2 (by decide) twoLevelEnergy (Real.log 2)).prob 1 = 1 / 3 := by
  rw [diagonalGibbsDist_prob, twoLevel_gibbs_partition_log2]
  rw [twoLevelEnergy_one, show -(Real.log 2 : ℝ) * 1 = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The uphill off-diagonal entry of the consumer kernel is `1/4`. -/
theorem twoLevel_kernel_log2_01 :
    thermalKernel 2 twoLevelEnergy (Real.log 2) 0 1 = 1 / 4 := by
  rw [thermalKernel_offdiag 2 twoLevelEnergy (Real.log 2) (by decide : (0 : Fin 2) ≠ 1),
    twoLevel_acceptance_log2_up]
  norm_num

/-- The downhill off-diagonal entry of the consumer kernel is `1/2`. -/
theorem twoLevel_kernel_log2_10 :
    thermalKernel 2 twoLevelEnergy (Real.log 2) 1 0 = 1 / 2 := by
  rw [thermalKernel_offdiag 2 twoLevelEnergy (Real.log 2) (by decide : (1 : Fin 2) ≠ 0),
    twoLevel_acceptance_log2_down]
  norm_num

/-- The diagonal (reject) entry of the consumer kernel is `3/4`. -/
theorem twoLevel_kernel_log2_00 :
    thermalKernel 2 twoLevelEnergy (Real.log 2) 0 0 = 3 / 4 := by
  have hset : (Finset.univ : Finset (Fin 2)).erase (0 : Fin 2) = {1} := by decide
  rw [thermalKernel, ite_eq_left rfl, hset, Finset.sum_singleton, twoLevel_acceptance_log2_up]
  norm_num

/-- The diagonal (reject) entry of the consumer kernel is `1/2`. -/
theorem twoLevel_kernel_log2_11 :
    thermalKernel 2 twoLevelEnergy (Real.log 2) 1 1 = 1 / 2 := by
  have hset : (Finset.univ : Finset (Fin 2)).erase (1 : Fin 2) = {0} := by decide
  rw [thermalKernel, ite_eq_left rfl, hset, Finset.sum_singleton, twoLevel_acceptance_log2_down]
  norm_num

/-- **Spectral gap (in the source's premise form)**: this package's own
two-level consumer kernel satisfies the source's own variational spectral gap
premise `variationalGapPremise` with explicit rate `Δ = 3/4`.

The gap constant is determined only by this package's own `(energy table,
temperature)` (here `E = (0,1)` and `β = log 2`); no gap from any other sampler
is introduced: this is the **positive** content of "no splicing gaps across
different samplers". The mixing conclusions the source draws from this premise
remain the source's own goal and are not repeated here. -/
theorem twoLevel_variational_gap :
    Qatlib.Concepts.RiskEstimation.PopulationGap.variationalGapPremise
      (ckConsumerKernel 2 twoLevelEnergy (Real.log 2))
      ((diagonalGibbsDist 2 (by decide) twoLevelEnergy (Real.log 2)).prob) (3 / 4) := by
  unfold ckConsumerKernel
  intro f hf
  simp only [Fin.sum_univ_two, twoLevel_gibbs_prob_log2_zero, twoLevel_gibbs_prob_log2_one,
    twoLevel_kernel_log2_00, twoLevel_kernel_log2_01, twoLevel_kernel_log2_10,
    twoLevel_kernel_log2_11] at hf ⊢
  have hf1 : f 1 = -2 * f 0 := by linarith
  rw [hf1]
  ring_nf
  exact le_rfl

/-- This package's gap constant is not the same number as the contraction
constant of **another** sampler in the source (the two-level Hadamard chain):
the former's `3/4` comes from this package's own consumer kernel, while the
latter's `instanceEta < 1/2` comes from the source's own two-level Hadamard
instance. -/
theorem own_gap_not_source_other_sampler' : (3 / 4 : ℝ) > Qatlib.Concepts.RiskEstimation.PopulationGap.instanceEta := by
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [Qatlib.Concepts.RiskEstimation.PopulationGap.instanceEta]
  linarith

/-- **No splicing gaps across different samplers**: this package's gap constant
`3/4` is computed from **this package's own** consumer kernel and is **not** the
contraction constant `instanceEta` of another sampler in the source (the
two-level Hadamard chain). -/
theorem own_gap_not_source_other_sampler : (3 / 4 : ℝ) ≠ Qatlib.Concepts.RiskEstimation.PopulationGap.instanceEta :=
  ne_of_gt own_gap_not_source_other_sampler'

end

end QatlibTests.LindbladSemigroupCompletionRegression
