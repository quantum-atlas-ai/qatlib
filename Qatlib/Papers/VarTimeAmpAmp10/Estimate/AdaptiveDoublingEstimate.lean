/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VarTimeAmpAmp10.Estimate.DoublingProcess
public import Qatlib.Papers.VarTimeAmpAmp10.AmplEstimateC
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive amplitude estimation by doubling phase resolution

[Ambainis2012], Section 3.2, [arXiv](https://arxiv.org/abs/1010.4458v2).
Run the counted median amplitude estimator on fresh registers. A round either
returns its observed estimate or doubles the next phase-counter resolution.
The acceptance threshold depends on that resolution, without using the
unknown stopped mass. The published median-error bound controls incorrect
acceptance and gives geometrically decreasing probability of continued
execution beyond the resolution needed for the true mass.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Qatlib.Papers.VarTimeAmpAmp10.Estimate

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.VarTimeAmpAmp10.AmplCascade
open Qatlib.Papers.VarTimeAmpAmp10.AmplEstimate
open Qatlib.Papers.VarTimeAmpAmp10.AmplEstimateC
open Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm
open Filter
open scoped BigOperators Classical ENNReal Matrix Topology

variable {a w : ℕ}

/-- The initial phase-counter resolution is two and each further round doubles it. -/
def roundResolution (i : ℕ) : ℕ := 2 ^ (i + 1)

/-- Every phase counter supports the source estimator. -/
theorem round_resolution_two (i : ℕ) : 2 ≤ roundResolution i := by
  unfold roundResolution
  rw [pow_succ']
  have h : 0 < (2 : ℕ) ^ i := by positivity
  omega

/-- The confidence schedule allots a summable error probability to successive rounds. -/
def roundRepetitions (confidence i : ℕ) : ℕ := confidenceReps (confidence + i + 2)

/-- Measured phase-counter labels at one round of the estimator. -/
abbrev RoundRecord (confidence i : ℕ) :=
  Fin (2 * roundRepetitions confidence i + 1) → Fin (roundResolution i)

/-- The observed probability estimate, decoded by the existing median circuit readout. -/
def roundEstimate (confidence i : ℕ) (y : RoundRecord confidence i) : ℝ :=
  estimatedWeight (roundResolution i) (roundRepetitions confidence i) y

/-- The stopping test uses only the resolution and the measured estimate. -/
def AcceptEstimate (M : ℕ) (e : ℝ) : Prop := 64 * (Real.pi / (M : ℝ)) ^ 2 ≤ e

/-- The result of inspecting at most `n` records, with an early return on the first acceptance. -/
def doublingReadout (confidence : ℕ) (records : (i : ℕ) → RoundRecord confidence i)
    (n : ℕ) : Option ℝ :=
  (firstAccepted (fun i =>
    decide (AcceptEstimate (roundResolution i) (roundEstimate confidence i (records i)))) n).map
      (fun i => roundEstimate confidence i (records i))

/-- The true probability of the stopping sector of the prepared state. -/
def stoppedMass (A : Matrix (OReg a w) (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) : ℝ :=
  MeasureProb (preparedAAState A j) (stopFinset f)

/-- The source circuit run at a particular resolution and confidence level. -/
def roundCircuit (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) :
    Circuit (FreshRegister (Fin (roundResolution i) × (Bool × OReg a w))
      (2 * roundRepetitions confidence i + 1)) :=
  estimateCircuit (roundResolution i) (roundRepetitions confidence i) A j f

/-- The finite law of one fresh counter sample. The round reads independent samples from it. -/
def roundCounterLaw (i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) :
    FinDist (Fin (roundResolution i)) :=
  aeLaw (roundResolution i) A j (stopFinset f) hA (round_resolution_two i)

/-- The product-record law is the actual Born law of the circuit at this round. -/
theorem round_record_born (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool)
    (y : RoundRecord confidence i) :
    (roundCounterLaw i A hA j f).probOf y =
      MeasureProb (Run (estimateOracleIdentity (roundResolution i) (roundRepetitions confidence i))
        (roundCircuit confidence i A j f)
        (estimateInput (roundResolution i) (round_resolution_two i) (roundRepetitions confidence i) j))
        (Finset.univ.filter fun x => vtFreshLabel (2 * roundRepetitions confidence i + 1) x = y) :=
  estimateCircuit_born_law _ (round_resolution_two i) _ A hA j f y

/-- Conditional probability of accepting the fresh record after reaching round `i`. -/
def roundAcceptance (confidence : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) (i : ℕ) : ℝ :=
  (roundCounterLaw i A hA j f).probEvent
    (fun y => AcceptEstimate (roundResolution i) (roundEstimate confidence i y))

/-- Conditional probability of accepting an estimate with relative error greater than one half. -/
def roundBadAcceptance (confidence : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) (i : ℕ) : ℝ :=
  (roundCounterLaw i A hA j f).probEvent (fun y =>
    AcceptEstimate (roundResolution i) (roundEstimate confidence i y) ∧
      (roundEstimate confidence i y) / 2 < |stoppedMass A j f - roundEstimate confidence i y|)

/-- The operation charge of the actual reached round in the source macro model. -/
def roundOperations (confidence : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (i : ℕ) : ℝ :=
  ((QueryCount (roundCircuit confidence i A j f) + GateCount (roundCircuit confidence i A j f) : ℕ) : ℝ)

private theorem event_mono {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}
    (d : FinDist X) (E F : (Fin L → X) → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x → F x) :
    d.probEvent E ≤ d.probEvent F := by
  unfold FinDist.probEvent
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩)
    (fun x _ _ => Finset.prod_nonneg fun z _ => d.nonneg (x z))

private theorem event_bounds {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}
    (d : FinDist X) (E : (Fin L → X) → Prop) [DecidablePred E] :
    0 ≤ d.probEvent E ∧ d.probEvent E ≤ 1 := by
  constructor
  · unfold FinDist.probEvent
    exact Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun z _ => d.nonneg (x z)
  · exact (event_mono d E (fun _ => True) (fun _ _ => True.intro)).trans (by
      simpa [FinDist.probEvent] using (d.sum_probOf L).le)

private theorem event_complement {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}
    (d : FinDist X) (E : (Fin L → X) → Prop) [DecidablePred E] :
    d.probEvent E + d.probEvent (fun y => ¬ E y) = 1 :=
  (Finset.sum_filter_add_sum_filter_not Finset.univ E d.probOf).trans (d.sum_probOf L)

private theorem radius_upper (p : ℝ) (M : ℕ) (hM : 0 < M) :
    bhmtRadius p M ≤ 2 * (Real.pi / (M : ℝ)) * Real.sqrt p + (Real.pi / (M : ℝ)) ^ 2 := by
  have hq : Real.sqrt (p * (1 - p)) ≤ Real.sqrt p := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  unfold bhmtRadius
  rw [div_pow]
  apply add_le_add _ le_rfl
  calc
    _ ≤ 2 * Real.pi * Real.sqrt p / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) hMr.le
    _ = _ := by ring

/-- Passing the observable threshold on a good median record certifies a relative error
of at most one half, without any assumed lower bound on the mass. -/
theorem accepted_good_record_relative_error {p e : ℝ} (hp : 0 ≤ p)
    (M : ℕ) (hM : 0 < M) (ha : AcceptEstimate M e) (he : |e - p| ≤ bhmtRadius p M) :
    |p - e| ≤ e / 2 := by
  let s := Real.pi / (M : ℝ)
  let t := Real.sqrt p
  have hs : 0 < s := div_pos Real.pi_pos (by exact_mod_cast hM)
  have ht : 0 ≤ t := Real.sqrt_nonneg p
  have ht2 : t ^ 2 = p := Real.sq_sqrt hp
  have hgood : |e - p| ≤ 2 * s * t + s ^ 2 := he.trans (radius_upper p M hM)
  change 64 * s ^ 2 ≤ e at ha
  have heu : e ≤ (t + s) ^ 2 := by nlinarith [(abs_le.mp hgood).2]
  have htlo : 7 * s ≤ t := by
    by_contra h
    have hl : t + s < 8 * s := by linarith
    have hl2 := (sq_lt_sq₀ (by linarith : 0 ≤ t + s) (by linarith : 0 ≤ 8 * s)).2 hl
    nlinarith
  have hsmall : 2 * s * t + s ^ 2 ≤ p / 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htlo) ht,
      mul_nonneg (sub_nonneg.mpr htlo) hs.le, sq_nonneg s]
  have hel : p - (2 * s * t + s ^ 2) ≤ e := by linarith [(abs_le.mp hgood).1]
  rw [abs_sub_comm]
  exact hgood.trans (by linarith)

/-- At sufficient resolution every record within the source error radius is accepted. -/
theorem good_record_accepts {p e : ℝ} (hp : 0 ≤ p)
    (M : ℕ) (hM : 0 < M) (hres : 10 * (Real.pi / (M : ℝ)) ≤ Real.sqrt p)
    (he : |e - p| ≤ bhmtRadius p M) : AcceptEstimate M e := by
  let s := Real.pi / (M : ℝ)
  let t := Real.sqrt p
  have hs : 0 < s := div_pos Real.pi_pos (by exact_mod_cast hM)
  have ht : 0 ≤ t := Real.sqrt_nonneg p
  have ht2 : t ^ 2 = p := Real.sq_sqrt hp
  have hgood : |e - p| ≤ 2 * s * t + s ^ 2 := he.trans (radius_upper p M hM)
  change 10 * s ≤ t at hres
  change 64 * s ^ 2 ≤ e
  nlinarith [(abs_le.mp hgood).1, mul_nonneg (sub_nonneg.mpr hres) ht,
    mul_nonneg (sub_nonneg.mpr hres) hs.le, sq_nonneg s]

private theorem round_abs_failure (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) :
    (roundCounterLaw i A hA j f).probEvent (fun y =>
      bhmtRadius (stoppedMass A j f) (roundResolution i) <
        |roundEstimate confidence i y - stoppedMass A j f|) ≤ (1 / 2 : ℝ) ^ (confidence + i + 2) :=
  (median_abs_failure _ (round_resolution_two i) (roundRepetitions confidence i) A hA j f).trans
    (confidenceReps_failure (confidence + i + 2))

/-- The probability of an accepted but inaccurate estimate is bounded by the round's
confidence allocation at every resolution, including the rounds before the threshold. -/
theorem round_bad_acceptance_le (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) :
    roundBadAcceptance confidence A hA j f i ≤ (1 / 2 : ℝ) ^ (confidence + i + 2) := by
  have hp : 0 ≤ stoppedMass A j f := measureProb_nonneg _ _
  have hM : 0 < roundResolution i := (by omega : 0 < 2).trans_le (round_resolution_two i)
  unfold roundBadAcceptance
  refine le_trans ?_ (round_abs_failure confidence i A hA j f)
  apply event_mono
  intro y hy
  exact lt_of_not_ge (fun h =>
    (not_lt_of_ge (accepted_good_record_relative_error hp _ hM hy.1 h)) hy.2)

/-- From sufficient resolution onwards, each reached round accepts with probability
at least three quarters. -/
theorem round_acceptance_ge (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool)
    (hres : 10 * (Real.pi / (roundResolution i : ℝ)) ≤ Real.sqrt (stoppedMass A j f)) :
    (3 / 4 : ℝ) ≤ roundAcceptance confidence A hA j f i := by
  have hp : 0 ≤ stoppedMass A j f := measureProb_nonneg _ _
  have hM : 0 < roundResolution i := (by omega : 0 < 2).trans_le (round_resolution_two i)
  let P (y : RoundRecord confidence i) :=
    AcceptEstimate (roundResolution i) (roundEstimate confidence i y)
  have hs := event_complement (roundCounterLaw i A hA j f) P
  have hrej : (roundCounterLaw i A hA j f).probEvent (fun y => ¬ P y) ≤
      (1 / 2 : ℝ) ^ (confidence + i + 2) := by
    refine le_trans ?_ (round_abs_failure confidence i A hA j f)
    apply event_mono
    intro y hy
    exact lt_of_not_ge (fun h => hy (good_record_accepts hp _ hM hres h))
  have hq : (1 / 2 : ℝ) ^ (confidence + i + 2) ≤ 1 / 4 := by
    rw [pow_add, show (1 / 2 : ℝ) ^ (2 : ℕ) = 1 / 4 by norm_num]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  change 3 / 4 ≤ (roundCounterLaw i A hA j f).probEvent P
  linarith

/-- At zero stopped mass the source estimator never produces an accepted record. -/
theorem round_acceptance_zero_of_zero_mass (confidence i : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (h0 : stoppedMass A j f = 0) :
    roundAcceptance confidence A hA j f i = 0 := by
  unfold roundAcceptance FinDist.probEvent
  refine Finset.sum_eq_zero fun y hy => ?_
  have haccept := (Finset.mem_filter.mp hy).2
  have hnn : 0 ≤ (roundCounterLaw i A hA j f).probOf y :=
    Finset.prod_nonneg fun z _ => (roundCounterLaw i A hA j f).nonneg (y z)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) hnn
  have hz := estimatedWeight_zero_support _ (round_resolution_two i) (roundRepetitions confidence i)
    A hA j f h0 y hpos
  change 64 * (Real.pi / (roundResolution i : ℝ)) ^ 2 ≤
    estimatedWeight (roundResolution i) (roundRepetitions confidence i) y at haccept
  rw [hz] at haccept
  have hM : (0 : ℝ) < roundResolution i :=
    by exact_mod_cast (show 0 < roundResolution i from (by omega : 0 < 2).trans_le (round_resolution_two i))
  exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos (div_pos Real.pi_pos hM) 2))) haccept

/-- The source's exact round ledger bounds actual operations by a linear confidence factor
times the doubled resolution. -/
theorem round_operations_le (confidence i : ℕ) (A : Matrix (OReg a w) (OReg a w) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) :
    roundOperations confidence A j f i ≤
      (12 * (12 * (confidence : ℝ) + 25)) * ((i : ℝ) + 1) * (2 : ℝ) ^ i := by
  unfold roundOperations roundCircuit
  rw [estimateCircuit_count _ (round_resolution_two i) _ A hA j f]
  have hr : 2 * roundRepetitions confidence i + 1 ≤ 12 * (confidence + i + 2) + 1 := by
    have h := confidenceReps_le (confidence + i + 2)
    unfold roundRepetitions
    omega
  have h := Nat.mul_le_mul hr (Nat.sub_le (6 * roundResolution i) 3)
  have hR : (((2 * roundRepetitions confidence i + 1) * (6 * roundResolution i - 3) : ℕ) : ℝ)
      ≤ (((12 * (confidence + i + 2) + 1) * (6 * roundResolution i) : ℕ) : ℝ) := by
    exact_mod_cast h
  refine hR.trans ?_
  push_cast
  rw [roundResolution, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hlinear : 12 * ((confidence : ℝ) + (i : ℝ) + 2) + 1 ≤
      (12 * (confidence : ℝ) + 25) * ((i : ℝ) + 1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) confidence) (Nat.cast_nonneg (α := ℝ) i)]
  calc
    _ ≤ ((12 * (confidence : ℝ) + 25) * ((i : ℝ) + 1)) * (6 * ((2 : ℝ) ^ i * 2)) :=
      mul_le_mul_of_nonneg_right hlinear (by positivity)
    _ = _ := by ring

/-- A sufficient scale determined by the mass, used only to state the cost bound. -/
def sufficientResolution (p : ℝ) : ℕ :=
  max 1 ⌈10 * Real.pi / Real.sqrt p⌉₊

/-- For positive mass, the cost scale grows inversely with its square root. -/
theorem sufficient_resolution_le {p : ℝ} (hp : 0 < p) :
    (sufficientResolution p : ℝ) ≤ 10 * Real.pi / Real.sqrt p + 1 := by
  have hq : 0 ≤ 10 * Real.pi / Real.sqrt p :=
    (div_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.2 hp)).le
  rw [sufficientResolution, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hq).le

private theorem pow_clog_le_twice (B : ℕ) (hB : 0 < B) : 2 ^ Nat.clog 2 B ≤ 2 * B := by
  by_cases h : 1 < B
  · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) h
    cases hclog : Nat.clog 2 B with
    | zero => rw [pow_zero]; omega
    | succ m =>
      simp only [hclog, Nat.pred_succ] at hp
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 hp.le
  · have h1 : B = 1 := by omega
    subst B
    simp

private theorem sufficient_round {p : ℝ} (hp : 0 < p) (i : ℕ)
    (hi : Nat.clog 2 (sufficientResolution p) ≤ i) :
    10 * (Real.pi / (roundResolution i : ℝ)) ≤ Real.sqrt p := by
  have hM : 0 < (roundResolution i : ℝ) := by
    exact_mod_cast (by have h := round_resolution_two i; omega : 0 < roundResolution i)
  have hs := Real.sqrt_pos.2 hp
  have hceil : ⌈10 * Real.pi / Real.sqrt p⌉₊ ≤ roundResolution i := by
    calc
      _ ≤ sufficientResolution p := le_max_right _ _
      _ ≤ 2 ^ Nat.clog 2 (sufficientResolution p) := Nat.le_pow_clog (by decide) _
      _ ≤ roundResolution i := by
        unfold roundResolution
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 10 * Real.pi / Real.sqrt p ≤ (roundResolution i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hM).2 (by
    simpa only [mul_comm (roundResolution i : ℝ) (Real.sqrt p)] using (div_le_iff₀ hs).1 hb)

/-- The actual adaptive estimator terminates almost surely when the input mass is positive.
Its expected query-plus-gate charge is bounded by an explicit logarithmic factor in the
sufficient resolution, and the probability of returning a bad estimate is below the
allotted confidence error. All probabilities and charges refer to the same circuits. -/
theorem adaptive_estimate_cost_and_confidence (confidence : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (hp : 0 < stoppedMass A j f) :
    let B := sufficientResolution (stoppedMass A j f)
    let p := roundAcceptance confidence A hA j f
    Tendsto (fun n => ∑ i ∈ Finset.range n, stopProbability p i) atTop (𝓝 1) ∧
    expectedCharge p (roundOperations confidence A j f) ≤
      ENNReal.ofReal ((12 * (12 * (confidence : ℝ) + 25)) *
        (2 * (B : ℝ)) * (3 * (Nat.clog 2 B : ℝ) + 4)) ∧
    expectedCharge p (roundBadAcceptance confidence A hA j f) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (confidence + 1)) := by
  let B := sufficientResolution (stoppedMass A j f)
  let m := Nat.clog 2 B
  let p := roundAcceptance confidence A hA j f
  have hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => event_bounds (roundCounterLaw i A hA j f) _
  have ha : ∀ i ≥ m, (3 / 4 : ℝ) ≤ p i :=
    fun i hi => round_acceptance_ge confidence i A hA j f (sufficient_round hp i hi)
  refine ⟨first_acceptance_tendsto_one p hp' m ha, ?_, ?_⟩
  · have h := expected_charge_doubling_le p (roundOperations confidence A j f) hp'
      (fun i => by unfold roundOperations; positivity) (12 * (12 * (confidence : ℝ) + 25))
      (by positivity) (fun i => round_operations_le confidence i A hA j f) m ha
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
    have hm : (2 : ℝ) ^ m ≤ 2 * (B : ℝ) := by exact_mod_cast pow_clog_le_twice B hB
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (by positivity)
  · exact expected_charge_dyadic_error_le p _ hp'
      (fun i => (event_bounds (roundCounterLaw i A hA j f) _).1)
      confidence (fun i => round_bad_acceptance_le confidence i A hA j f)

/-- The logarithmic charge bound and confidence guarantee apply to the actual
unitary word of the existing estimate-driven amplification cascade. -/
theorem estimated_cascade_adaptive_bound (M r m confidence : ℕ)
    (pairs : List (Window a w × (Fin (2 * r + 1) → Fin M)))
    (j : OReg a w) (f : Addr a → Bool)
    (hp : 0 < stoppedMass (cascadeWord (estimatedCascade M r m pairs)) j f) :
    let A := cascadeWord (estimatedCascade M r m pairs)
    let hA := estimatedCascade_uni M r m pairs
    let B := sufficientResolution (stoppedMass A j f)
    let p := roundAcceptance confidence A hA j f
    expectedCharge p (roundOperations confidence A j f) ≤
      ENNReal.ofReal ((12 * (12 * (confidence : ℝ) + 25)) *
        (2 * (B : ℝ)) * (3 * (Nat.clog 2 B : ℝ) + 4)) ∧
    expectedCharge p (roundBadAcceptance confidence A hA j f) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (confidence + 1)) :=
  (adaptive_estimate_cost_and_confidence confidence _
    (estimatedCascade_uni M r m pairs) j f hp).2

end Qatlib.Papers.VarTimeAmpAmp10.Estimate
