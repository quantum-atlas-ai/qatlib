/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VarTimeAmpAmp10.Estimate.AdaptiveDoubling
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Expected operation cost of adaptive doubling

For [Ambainis2012], Theorem 4, the estimator can stop before the
worst-case cap. The reach probability is the product of the previous
continuation probabilities from independent fresh rounds. We charge for
every executed round and for exactly one terminal action, either a
successful stopping action or exhaustion of the cap. The tail bound
includes the cost of continuing after an inaccurate median.

See [the preprint](https://arxiv.org/abs/1010.4458).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.VarTimeAmpAmp10.Estimate

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CircuitLang.XorOracle
open Qatlib.Papers.VarTimeAmpAmp10.AmplEstimate
open Qatlib.Papers.VarTimeAmpAmp10.AmplCascade
open Qatlib.Papers.VarTimeAmpAmp10.CoherentStop
open Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm
open scoped BigOperators Matrix

/-- The probability of reaching a round when each fresh continuation
decision has the indicated conditional probability. -/
def doublingReach (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => doublingReach q i * q i

/-- The full paid operation cost counts sampling and control on each
reached round and a terminal action on every run. -/
def expectedDoublingCost (q roundCost finishCost : ℕ → ℝ)
    (prepareCost abortCost : ℝ) (N : ℕ) : ℝ :=
  prepareCost +
    (∑ i ∈ Finset.range N, doublingReach q i * roundCost i) +
    (∑ i ∈ Finset.range N, (doublingReach q i * (1 - q i)) * finishCost i) +
    doublingReach q N * abortCost

/-- Reach probabilities remain within the probability interval. -/
theorem doubling_reach_mem_Icc (q : ℕ → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    doublingReach q i ∈ Set.Icc (0 : ℝ) 1 := by
  induction i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ i ih =>
    change 0 ≤ doublingReach q i * q i ∧ doublingReach q i * q i ≤ 1
    exact ⟨mul_nonneg ih.1 (hq i).1,
      ((mul_le_mul_of_nonneg_right ih.2 (hq i).1).trans_eq (one_mul _)).trans (hq i).2⟩

/-- The terminal probabilities telescope, with the probability of
exhausting the cap included as the last term. -/
theorem doubling_terminal_probability (q : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, doublingReach q i * (1 - q i)) + doublingReach q N = 1 := by
  induction N with
  | zero => simp [doublingReach]
  | succ N ih =>
    rw [Finset.sum_range_succ, doublingReach]
    linarith only [ih, show doublingReach q N * (1 - q N) + doublingReach q N * q N =
      doublingReach q N by ring]

/-- If continuation after the ready round is at most one quarter,
the reach probabilities have a geometric tail. -/
theorem doubling_reach_le_quarter_pow (q : ℕ → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (J n : ℕ) (htail : ∀ i, J ≤ i → q i ≤ 1 / 4) :
    doublingReach q (J + n) ≤ (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero => simpa only [Nat.add_zero, pow_zero] using (doubling_reach_mem_Icc q hq J).2
  | succ n ih =>
    rw [Nat.add_succ, doublingReach, pow_succ]
    exact mul_le_mul ih (htail _ (Nat.le_add_right J n)) (hq _).1 (by positivity)

/-- Finite dyadic prefix cost before charging reach probabilities. -/
theorem sum_doubling_resolution (N : ℕ) :
    (∑ i ∈ Finset.range N, (doublingResolution i : ℝ)) = (2 : ℝ) ^ (N + 1) - 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [doublingResolution, Nat.cast_pow, Nat.cast_ofNat, pow_succ _ (N + 1)]
    ring

/-- The expected cost of the reached rounds is at most three times the
linear cost of the first guaranteed-ready resolution. The prefix costs
one such unit and the tail costs at most two. -/
theorem expected_doubling_rounds_le (q roundCost : ℕ → ℝ) (N J : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hJN : J ≤ N)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (hcost : ∀ i, 0 ≤ roundCost i ∧ roundCost i ≤ C * (doublingResolution i : ℝ))
    (htail : ∀ i, J ≤ i → q i ≤ 1 / 4) :
    (∑ i ∈ Finset.range N, doublingReach q i * roundCost i) ≤
      3 * C * (doublingResolution J : ℝ) := by
  let M := (doublingResolution J : ℝ)
  have hpre : (∑ i ∈ Finset.range J, doublingReach q i * roundCost i) ≤ C * M := by
    calc
      _ ≤ ∑ i ∈ Finset.range J, C * (doublingResolution i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact ((mul_le_mul_of_nonneg_right (doubling_reach_mem_Icc q hq i).2 (hcost i).1).trans_eq
          (one_mul _)).trans (hcost i).2
      _ = C * (M - 2) := by
        rw [← Finset.mul_sum, sum_doubling_resolution]
        simp only [M, doublingResolution, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ C * M := mul_le_mul_of_nonneg_left (by linarith) hC
  have hstep (i : ℕ) :
      doublingReach q (J + i) * roundCost (J + i) ≤
        (C * M) * (1 / 2 : ℝ) ^ i := by
    calc
      _ ≤ (1 / 4 : ℝ) ^ i * (C * (doublingResolution (J + i) : ℝ)) :=
        mul_le_mul (doubling_reach_le_quarter_pow q hq J i htail) (hcost _).2
          (hcost _).1 (by positivity)
      _ = _ := by
        simp only [M, doublingResolution, Nat.cast_pow, Nat.cast_ofNat]
        rw [show J + i + 1 = (J + 1) + i by omega, pow_add]
        calc
          _ = (C * (2 : ℝ) ^ (J + 1)) * ((1 / 4 : ℝ) ^ i * 2 ^ i) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
  have hgeom (k : ℕ) : (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    have h := geom_sum_mul (1 / 2 : ℝ) k
    nlinarith only [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hpost :
      (∑ i ∈ Finset.range (N - J), doublingReach q (J + i) * roundCost (J + i)) ≤
        2 * C * M := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - J), (C * M) * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => hstep i
      _ ≤ _ := by
        rw [← Finset.mul_sum, show 2 * C * M = (C * M) * 2 by ring]
        exact mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
  have hsplit := Finset.sum_range_add (fun i => doublingReach q i * roundCost i) J (N - J)
  rw [Nat.add_sub_of_le hJN] at hsplit
  rw [hsplit]
  nlinarith only [hpre, hpost]

/-- The expected operation bound includes setup and both ways of
finishing, using an upper bound on either terminal charge. -/
theorem expected_doubling_cost_le (q roundCost finishCost : ℕ → ℝ)
    (prepareCost abortCost B C : ℝ) (N J : ℕ)
    (hC : 0 ≤ C) (hJN : J ≤ N) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (hcost : ∀ i, 0 ≤ roundCost i ∧ roundCost i ≤ C * (doublingResolution i : ℝ))
    (htail : ∀ i, J ≤ i → q i ≤ 1 / 4)
    (hfinish : ∀ i, finishCost i ≤ B) (habort : abortCost ≤ B) :
    expectedDoublingCost q roundCost finishCost prepareCost abortCost N ≤
      prepareCost + 3 * C * (doublingResolution J : ℝ) + B := by
  have hloop := expected_doubling_rounds_le q roundCost N J hC hJN hq hcost htail
  have hterm : (∑ i ∈ Finset.range N, (doublingReach q i * (1 - q i)) * finishCost i) +
      doublingReach q N * abortCost ≤ B := by
    calc
      _ ≤ (∑ i ∈ Finset.range N, (doublingReach q i * (1 - q i)) * B) +
          doublingReach q N * B := by
        apply add_le_add
        · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfinish i)
            (mul_nonneg (doubling_reach_mem_Icc q hq i).1 (sub_nonneg.mpr (hq i).2))
        · exact mul_le_mul_of_nonneg_left habort (doubling_reach_mem_Icc q hq N).1
      _ = _ := by
        rw [← Finset.sum_mul, ← add_mul, doubling_terminal_probability, one_mul]
  unfold expectedDoublingCost
  linarith only [hloop, hterm]

/-- Actual counted queries and gates of one fresh median round, with
an explicit charge for its classical comparison and bookkeeping. -/
def adaptiveRoundOperations {a w : ℕ} (r i : ℕ) (control : ℕ → ℝ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (j : OReg a w) (f : Addr a → Bool) : ℝ :=
  ((QueryCount (estimateCircuit (doublingResolution i) r A j f) +
    GateCount (estimateCircuit (doublingResolution i) r A j f) : ℕ) : ℝ) + control i

/-- The full expected cost of the adaptive counted estimator follows
from the true-mass readiness scale and fresh median failure. The cap
may be chosen from a promised mass floor. All circuit queries, gates,
comparison charges and the terminal action are accounted for. -/
theorem expected_adaptive_estimation_operations_le {a w : ℕ} (c : ℝ) (r N J : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (hc : 0 < c) (hr : 12 ≤ r) (hJN : J ≤ N)
    (hready : adaptiveReady c (doublingResolution J) (MeasureProb (preparedAAState A j) (stopFinset f)))
    (control finish : ℕ → ℝ) (prepare abort bound controlBound : ℝ)
    (hctl : 0 ≤ controlBound) (hcontrol : ∀ i, 0 ≤ control i ∧
      control i ≤ controlBound * (doublingResolution i : ℝ))
    (hfinish : ∀ i, finish i ≤ bound) (habort : abort ≤ bound) :
    expectedDoublingCost (fun i => adaptiveContinueChance c r i A hA j f)
      (fun i => adaptiveRoundOperations r i control A j f) finish prepare abort N ≤
      prepare + 3 * (6 * (2 * (r : ℝ) + 1) + controlBound) * (doublingResolution J : ℝ) + bound := by
  apply expected_doubling_cost_le _ _ _ _ _ _ _ N J
    (by positivity) hJN (fun i => adaptive_continue_chance_mem_Icc c r i A hA j f)
  · intro i
    unfold adaptiveRoundOperations
    rw [estimateCircuit_count _ (doublingResolution_two i) r A hA j f]
    refine ⟨add_nonneg (by positivity) (hcontrol i).1, ?_⟩
    have hnat : (2 * r + 1) * (6 * doublingResolution i - 3) ≤
        (2 * r + 1) * (6 * doublingResolution i) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hreal : (((2 * r + 1) * (6 * doublingResolution i - 3) : ℕ) : ℝ) ≤
        (2 * (r : ℝ) + 1) * (6 * (doublingResolution i : ℝ)) := by exact_mod_cast hnat
    nlinarith only [hreal, (hcontrol i).2]
  · intro i hi
    have hres : doublingResolution J ≤ doublingResolution i :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (8 / 9 : ℝ) ^ r := adaptive_continue_chance_le c r i A hA j f hc
        (adaptive_ready_mono hc (doublingResolution_two J) hres hready)
      _ ≤ (8 / 9 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ ≤ _ := by norm_num
  · exact hfinish
  · exact habort

/-- When the cap reaches the ready scale, the full expected cost is
linear in the reciprocal square root of the true positive mass.
The factor of two accounts for rounding the ready scale up to a
dyadic resolution. -/
theorem expected_adaptive_estimation_operations_by_mass {a w : ℕ} (c : ℝ) (r N : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (hc : 0 < c) (hr : 12 ≤ r)
    {mass : ℝ} (hmass : mass = MeasureProb (preparedAAState A j) (stopFinset f))
    (hpos : 0 < mass) (hcap : adaptiveReady c (doublingResolution N) mass)
    (control finish : ℕ → ℝ) (prepare abort bound controlBound : ℝ)
    (hctl : 0 ≤ controlBound) (hcontrol : ∀ i, 0 ≤ control i ∧
      control i ≤ controlBound * (doublingResolution i : ℝ))
    (hfinish : ∀ i, finish i ≤ bound) (habort : abort ≤ bound) :
    expectedDoublingCost (fun i => adaptiveContinueChance c r i A hA j f)
      (fun i => adaptiveRoundOperations r i control A j f) finish prepare abort N ≤
      prepare + 3 * (6 * (2 * (r : ℝ) + 1) + controlBound) *
        max 2 (2 * adaptiveReadyScale c mass) + bound := by
  obtain ⟨J, hJ, hres, hleast⟩ := exists_adaptive_ready_resolution hc hpos
  have hJN : J ≤ N := le_of_not_gt fun h => hleast N h hcap
  have hloop := expected_adaptive_estimation_operations_le c r N J A hA j f hc hr hJN
    (hmass ▸ hJ) control finish prepare abort bound controlBound hctl hcontrol hfinish habort
  refine hloop.trans ?_
  have hh := mul_le_mul_of_nonneg_left hres
    (show 0 ≤ 3 * (6 * (2 * (r : ℝ) + 1) + controlBound) by positivity)
  linarith only [hh]

/-- At zero mass the estimator always pays exactly for the whole
capped schedule and the cap's terminal action. -/
theorem expected_adaptive_estimation_operations_of_zero {a w : ℕ} (c : ℝ) (r N : ℕ)
    (A : Matrix (OReg a w) (OReg a w) ℂ) (hA : A ∈ Matrix.unitaryGroup (OReg a w) ℂ)
    (j : OReg a w) (f : Addr a → Bool) (control finish : ℕ → ℝ) (prepare abort : ℝ)
    (hz : MeasureProb (preparedAAState A j) (stopFinset f) = 0) :
    expectedDoublingCost (fun i => adaptiveContinueChance c r i A hA j f)
      (fun i => adaptiveRoundOperations r i control A j f) finish prepare abort N =
      prepare + (∑ i ∈ Finset.range N, adaptiveRoundOperations r i control A j f) + abort := by
  have hq : (fun i => adaptiveContinueChance c r i A hA j f) = (fun _ => (1 : ℝ)) :=
    funext fun i => adaptive_continue_chance_eq_one_of_zero c r i A hA j f hz
  rw [hq]
  have hreach (i : ℕ) : doublingReach (fun _ => (1 : ℝ)) i = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [doublingReach, ih, mul_one]
  simp only [expectedDoublingCost, hreach, sub_self, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

end Qatlib.Papers.VarTimeAmpAmp10.Estimate
