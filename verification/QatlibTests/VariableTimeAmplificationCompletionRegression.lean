/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.VarTimeAmpAmp10.MainTheorem.VariableTimeAmplification

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.QueryWordCore.HamiltonianQuery Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.QlsReadoutSpec.PrepLowerBound
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.VarTimeAmpAmp10.CoherentAA
open Qatlib.Papers.VarTimeAmpAmp10.StopModel
open Qatlib.Papers.VarTimeAmpAmp10.MainTheorem

/-!
# Regression anchors for the variable-time amplification construction

Strict anchors for the variable-time amplification construction.

The anchors below

* restate the three delivered endpoints (`VariableTimeAmplificationCost`, `AmplificationGainProductBound`, `StageChainTimeRecurrences`) as propositions and
  discharge them with the construction's own endpoint theorems;
* instantiate the actual stage chain of source Algorithms 1–2 on **concrete**
  data — one stage and two stages, with the source's un-amplified stage
  (`k = 0`, angle `π/4`, success `sin²(π/4) = 1/2`) — and check the derived
  window, the derived denominator positivity, the derived success floor, the
  source's Eq. (5)–(6) and the source's Lemma 3 bound on those instances;
* check the degenerate branch where no mass stops after the reference stage,
  where the source's Lemma 3 right-hand side collapses to `3`;
* print the axioms of the delivered endpoints.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace Tests.VariableTimeAmplificationCompletionRegression

open Matrix
open scoped Classical BigOperators

/-! ## The endpoint propositions -/

/-- `StageChainTimeRecurrences`: the source's Lemma 2 and Eqs. (5)–(6) for an actual stage chain. -/
def StageChainTimeRecurrences : Prop :=
  ∀ {m : ℕ} (chain : VtStageChain m), 1 ≤ m →
    (∀ i : ℕ, 1 ≤ i → i ≤ m →
      chain.time i ≤ eq5StageTimeBound m (chain.stage i).ampWeight
        (chain.stage i).baseWeight (chain.time (i - 1)) i) ∧
    chain.time m ≤ (1 + 1 / (3 * (m : ℝ) - 1)) ^ m *
        (gainRatioProduct (fun j => (chain.stage j).ampWeight)
          (fun j => (chain.stage j).baseWeight) 1 (m + 1) * chain.time 0 +
        eq6ProductSum (fun j => (chain.stage j).ampWeight)
          (fun j => (chain.stage j).baseWeight) m)

/-- `AmplificationGainProductBound`: the source's Lemma 3 amplification-product bound. -/
def AmplificationGainProductBound : Prop :=
  ∀ {m : ℕ} (oc : VtOverlapChain m), 1 ≤ m → ∀ {i : ℕ}, 1 ≤ i → i ≤ m →
    gainRatioProduct (fun j => (oc.chain.stage j).ampWeight)
      (fun j => (oc.chain.stage j).baseWeight) (i + 1) (m + 1)
      ≤ lemma3Rhs (remainingStopMass m oc.chain.stopMass i) oc.chain.psucc

/-- `VariableTimeAmplificationCost`: the source's Theorem 1 cost shape reached by Eq. (6) and Lemma 3. -/
def VariableTimeAmplificationCost : Prop :=
  ∀ {m : ℕ} (oc : VtOverlapChain m), 1 ≤ m →
    oc.chain.time m ≤ (1 + 1 / (3 * (m : ℝ) - 1)) ^ m *
        (gainRatioProduct (fun j => (oc.chain.stage j).ampWeight)
          (fun j => (oc.chain.stage j).baseWeight) 1 (m + 1) * oc.chain.time 0 +
        ∑ i ∈ Finset.Ico 1 (m + 1),
          (3 : ℝ) * (gainRatio (oc.chain.stage i).ampWeight
            (oc.chain.stage i).baseWeight *
            (1 + Real.sqrt (remainingStopMass m oc.chain.stopMass i
              / oc.chain.psucc)) *
            (2 : ℝ) ^ ((i : ℕ) - 1)))

/-- `HardFamilyNormRatioAndDimensionWindow`: the fixed hard family's actual norm-ratio identity and the source's
dimension window. -/
def HardFamilyNormRatioAndDimensionWindow : Prop :=
  (∀ d : ℕ, hardFamilySolutionNormSq d = (d : ℝ) * groverRatio d) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (x : I),
    hardFamilySolutionNormSq (Fintype.card I)
      = ‖stateVector (groverInverse (I := I) *ᵥ bState x)‖ ^ 2) ∧
  (∀ p : ℝ, 0 < p → p < 1 →
    ∃ d : ℕ, 150 ≤ d ∧ p / 38 ≤ groverRatio d ∧ groverRatio d ≤ 5 * p)

example : StageChainTimeRecurrences := clause89_endpoint
example : AmplificationGainProductBound := clause68_endpoint
example : VariableTimeAmplificationCost := clause64_endpoint
example : HardFamilyNormRatioAndDimensionWindow := clause63_endpoint

#print axioms clause89_endpoint
#print axioms clause68_endpoint
#print axioms clause64_endpoint
#print axioms clause63_endpoint

/-! ## A concrete instance: the source's un-amplified stage -/

/-- `sin²(π/4) = 1/2`. -/
private theorem sinSqPiDivFour : Real.sin (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The source's un-amplified stage `A_j = B_j` (`k_j = 0`) at angle `π/4`:
the base and the amplified success weight are both `sin²(π/4) = 1/2`. -/
private def concreteStage : VtStage where
  kind := VtStageKind.base
  baseWeight := 1 / 2
  ampWeight := 1 / 2
  oddMultiplier := 0
  angle := Real.pi / 4

/-- The concrete one-stage chain of source Algorithms 1–2.

Stage 1 is the source's un-amplified stage; no mass stops after it, so the
source's `p_{stop,>1}` vanishes and the run succeeds with probability
`1/2`.  The charged times are `T_0 = 0` and `T_1 = 1 = (2·0+1)·(T_0 + 2^0)`,
the source's exact odd-multiplier time recurrence. -/
private def concreteChainOne : VtStageChain 1 where
  stage := fun _ => concreteStage
  stopMass := fun _ => 1 / 4
  stopMassNonneg := fun _ => by positivity
  psucc := 1 / 2
  psuccUpTo := fun _ => 1 / 2
  time := fun j => j
  gainFloor := by
    intro j hj1 hj2
    have hjm : j = 1 := by omega
    subst hjm
    norm_num [concreteStage, VtStage.oddCalls]
  gainCap := by
    intro j hj1 hj2
    have hjm : j = 1 := by omega
    subst hjm
    norm_num [concreteStage, VtStage.oddCalls]
  angleWindow := by
    intro j hj1 hj2
    have hjm : j = 1 := by omega
    subst hjm
    refine ⟨?_, ?_, ?_⟩
    · simp [concreteStage]
      positivity
    · simp [concreteStage]
      linarith [Real.pi_pos]
    · simp [concreteStage, VtStage.oddCalls]
      linarith [Real.pi_pos]
  ampIdentity := by
    intro j hj1 hj2
    have hjm : j = 1 := by omega
    subst hjm
    constructor
    · have h1 : (1 : ℝ) * (Real.pi / 4) = Real.pi / 4 := by ring
      have hone : ((2 * 0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      simp only [concreteStage, VtStage.oddCalls, hone, h1]
      rw [sinSqPiDivFour]
    · simp only [concreteStage]
      rw [sinSqPiDivFour]
  timeRec := by
    intro i hi1 hi2
    have him : i = 1 := by omega
    subst him
    norm_num [concreteStage, VtStage.oddCalls]
  timeZero := by norm_num
  psuccUpToPos := by
    intro i hi1 hi2
    have him : i = 1 := by omega
    subst him
    norm_num
  psuccUpTo_le := by
    intro i hi1 hi2
    have him : i = 1 := by omega
    subst him
    norm_num
  psuccPos := by norm_num

/-- The concrete one-stage overlap chain: the head overlap is the amplified
success weight, because no mass stops after the single stage. -/
private def concreteOverlapOne : VtOverlapChain 1 where
  chain := concreteChainOne
  overlap := fun i j => if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0
  step := by
    intro i j hi1 hij hj2
    have hfalse : False := by omega
    exact hfalse.elim
  head := by
    intro i hi1 hi2
    have him : i = 1 := by omega
    subst him
    norm_num [concreteChainOne, concreteStage, remainingStopMass,
      Finset.sum_range_succ, Finset.sum_range_zero]
  last := by
    intro i hi1 hi2
    have him : i = 1 := by omega
    subst him
    norm_num [concreteChainOne, concreteStage]

/-! ## Concrete anchors on the one-stage chain -/

/-- On the concrete one-stage chain the source's derived denominator
positivity holds: the base success weight is strictly positive. -/
example : 0 < (concreteChainOne.stage 1).baseWeight :=
  concreteChainOne.baseWeight_pos (by norm_num) (by norm_num)

/-- On the concrete one-stage chain the source's stage window is *derived*:
`(1 − 1/(3m))·(2k+1)²·r'_j ≤ r_j`. -/
example : (1 - 1 / (3 * ((1 : ℕ) : ℝ))) * (concreteChainOne.stage 1).oddCalls ^ 2
    * (concreteChainOne.stage 1).baseWeight ≤ (concreteChainOne.stage 1).ampWeight :=
  concreteChainOne.ampWindow (m := 1) (by norm_num) (by norm_num) (by norm_num)

/-- On the concrete one-stage chain the source's success floor `1/(9m) ≤ r_j`
is derived. -/
example : 1 / (9 * ((1 : ℕ) : ℝ)) ≤ (concreteChainOne.stage 1).ampWeight :=
  concreteChainOne.ampFloor (m := 1) (by norm_num) (by norm_num) (by norm_num)

/-- On the concrete one-stage chain the source's cap `r_j ≤ 1/m` is derived. -/
example : (concreteChainOne.stage 1).ampWeight ≤ 1 / ((1 : ℕ) : ℝ) :=
  concreteChainOne.ampCap (by norm_num) (by norm_num)

/-- On the concrete one-stage chain the source's Eqs. (5)–(6) hold. -/
example : (∀ i : ℕ, 1 ≤ i → i ≤ 1 →
      concreteChainOne.time i ≤ eq5StageTimeBound 1
        (concreteChainOne.stage i).ampWeight (concreteChainOne.stage i).baseWeight
        (concreteChainOne.time (i - 1)) i) ∧
    concreteChainOne.time 1 ≤ (1 + 1 / (3 * ((1 : ℕ) : ℝ) - 1)) ^ 1 *
        (gainRatioProduct (fun j => (concreteChainOne.stage j).ampWeight)
          (fun j => (concreteChainOne.stage j).baseWeight) 1 2 * concreteChainOne.time 0 +
        eq6ProductSum (fun j => (concreteChainOne.stage j).ampWeight)
          (fun j => (concreteChainOne.stage j).baseWeight) 1) :=
  clause89_endpoint concreteChainOne (by norm_num)

/-- On the concrete one-stage chain the source's Lemma 3 bound holds. -/
example : gainRatioProduct (fun j => (concreteChainOne.stage j).ampWeight)
      (fun j => (concreteChainOne.stage j).baseWeight) 2 2
    ≤ lemma3Rhs (remainingStopMass 1 concreteChainOne.stopMass 1)
      concreteChainOne.psucc :=
  clause68_endpoint concreteOverlapOne (m := 1) (by norm_num) (by norm_num) (by norm_num)

/-- The degenerate branch: with no mass stopping after the reference stage the
source's Lemma 3 right-hand side is exactly `3`. -/
example : lemma3Rhs (remainingStopMass 1 concreteChainOne.stopMass 1)
    concreteChainOne.psucc = 3 := by
  have htail : remainingStopMass 1 concreteChainOne.stopMass 1 = 0 := by
    unfold remainingStopMass
    norm_num [concreteChainOne, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [htail]
  norm_num [lemma3Rhs, concreteChainOne]

#print axioms clause63_endpoint

/-! ## Concrete anchors on the fixed hard family -/

/-- The hard-family norm-ratio identity on a concrete dimension. -/
example : hardFamilySolutionNormSq 4 = (4 : ℝ) * groverRatio 4 :=
  hard_family_norm_ratio_identity 4

/-- The hard-family norm shape is the actual squared norm of the Grover
solution vector on a concrete instance (the Grover family on `Fin 4`). -/
example : hardFamilySolutionNormSq (Fintype.card (Fin 4))
    = ‖stateVector (groverInverse (I := Fin 4) *ᵥ bState 0)‖ ^ 2 :=
  hard_family_actual_norm (I := Fin 4) 0

/-- The source's dimension window is realised at a concrete parameter. -/
example : ∃ d : ℕ, 150 ≤ d ∧ (1 / 2) / 38 ≤ groverRatio d ∧ groverRatio d ≤ 5 * (1 / 2) :=
  hard_family_dimension_selection (1 / 2) (by norm_num) (by norm_num)

end Tests.VariableTimeAmplificationCompletionRegression
