/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First acceptance and expected cost for increasing-resolution trials

An attempted stage draws a fresh record and either halts or advances to
the next stage. The reach probability is the product of previous rejection
probabilities. Expected charges count each attempted stage once, including
the stage that halts. Doubling the cost scale remains summable if the rejection
probability is at most one quarter beyond a finite threshold.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.VarTimeAmpAmp10.Estimate

open Filter
open scoped BigOperators Topology ENNReal

/-- Scan at most `n` records, returning the index of the first accepted one. -/
def firstAccepted (accept : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match firstAccepted accept n with
    | some i => some i
    | none => if accept n then some n else none

/-- No stage is selected exactly when each inspected stage rejects. -/
theorem first_accepted_none_iff (accept : ℕ → Bool) (n : ℕ) :
    firstAccepted accept n = none ↔ ∀ i < n, accept i = false := by
  induction n with
  | zero => simp [firstAccepted]
  | succ n ih =>
    cases h : firstAccepted accept n with
    | none =>
      have hprev := ih.mp h
      cases hn : accept n
      · simp only [firstAccepted, h, hn]
        exact ⟨fun _ i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt
          · exact hn, fun _ => rfl⟩
      · simp only [firstAccepted, h, hn]
        exact ⟨fun z => by contradiction, fun z => by
          have hz := z n (Nat.lt_succ_self _)
          simp [hn] at hz⟩
    | some j =>
      simp only [firstAccepted, h]
      exact ⟨fun z => by contradiction, fun z => by
        have hnone := ih.mpr (fun i hi => z i (Nat.lt_succ_of_lt hi))
        simp [h] at hnone⟩

/-- The selected record accepts and all earlier records reject. -/
theorem first_accepted_spec {accept : ℕ → Bool} {n i : ℕ}
    (h : firstAccepted accept n = some i) :
    i < n ∧ accept i = true ∧ ∀ j < i, accept j = false := by
  induction n with
  | zero => simp [firstAccepted] at h
  | succ n ih =>
    cases hpre : firstAccepted accept n with
    | none =>
      cases hn : accept n
      · simp [firstAccepted, hpre, hn] at h
      · have hi : n = i := Option.some.inj (by simpa [firstAccepted, hpre, hn] using h)
        subst i
        exact ⟨Nat.lt_succ_self _, hn, (first_accepted_none_iff accept n).1 hpre⟩
    | some j =>
      have hi : j = i := Option.some.inj (by simpa [firstAccepted, hpre] using h)
      subst j
      obtain ⟨hlt, ha, hp⟩ := ih hpre
      exact ⟨Nat.lt_succ_of_lt hlt, ha, hp⟩

/-- Probability of reaching stage `n` when reached stage `i` accepts with probability `p i`. -/
def reachProbability (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - p i)

/-- Probability of first acceptance at stage `n`. -/
def stopProbability (p : ℕ → ℝ) (n : ℕ) : ℝ := reachProbability p n * p n

/-- Advancing multiplies the probability of reaching a stage by its rejection probability. -/
theorem reach_probability_succ (p : ℕ → ℝ) (n : ℕ) :
    reachProbability p (n + 1) = reachProbability p n * (1 - p n) :=
  Finset.prod_range_succ _ _

/-- Each finite prefix partitions into first-acceptance events and the event of still running. -/
theorem first_acceptance_mass (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, stopProbability p i) = 1 - reachProbability p n := by
  induction n with
  | zero => simp [reachProbability]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, reach_probability_succ, stopProbability]
    ring

/-- The probability of reaching a stage lies in the unit interval. -/
theorem reach_probability_bounds (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    0 ≤ reachProbability p n ∧ reachProbability p n ≤ 1 := by
  induction n with
  | zero => simp [reachProbability]
  | succ n ih =>
    rw [reach_probability_succ]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr (hp n).2),
      (mul_le_of_le_one_right ih.1 (by linarith [(hp n).1])).trans ih.2⟩

/-- Once each reached stage accepts with probability at least three quarters,
the probability of still running decays by a factor at most one quarter per round. -/
theorem reach_probability_geometric (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (m : ℕ) (haccept : ∀ i ≥ m, (3 / 4 : ℝ) ≤ p i) (j : ℕ) :
    reachProbability p (m + j) ≤ (1 / 4 : ℝ) ^ j := by
  induction j with
  | zero => simpa using (reach_probability_bounds p hp m).2
  | succ j ih =>
    rw [Nat.add_succ, reach_probability_succ, pow_succ]
    have hrej : 1 - p (m + j) ≤ 1 / 4 := by linarith [haccept (m + j) (by omega)]
    exact mul_le_mul ih hrej (sub_nonneg.mpr (hp (m + j)).2) (by positivity)

/-- The finite stopping probabilities converge to one, so the process terminates almost surely. -/
theorem first_acceptance_tendsto_one (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (m : ℕ) (haccept : ∀ i ≥ m, (3 / 4 : ℝ) ≤ p i) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, stopProbability p i) atTop (𝓝 1) := by
  have hshift : Tendsto (fun j => reachProbability p (j + m)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (reach_probability_bounds p hp (j + m)).1)
      (fun j => by simpa only [Nat.add_comm j m] using reach_probability_geometric p hp m haccept j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  have hreach : Tendsto (reachProbability p) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat m).1 hshift
  simpa only [first_acceptance_mass, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hreach

/-- Finite-prefix expected charge, with the charge paid only when the stage is reached. -/
def chargedThrough (p charge : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, reachProbability p i * charge i

/-- Total expected charge as an extended real, so divergent cost is retained. -/
noncomputable def expectedCharge (p charge : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (chargedThrough p charge n)

private theorem sum_two (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℝ) ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_half (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_weighted_half (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ) * (1 / 2 : ℝ) ^ i) =
      2 - (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_succ]; ring

/-- Expected cost of a doubling schedule with at most linear per-stage overhead.
The bound charges the entire prefix before the acceptance threshold and the
geometrically weighted tail after it. -/
theorem expected_charge_doubling_le (p charge : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hcharge : ∀ i, 0 ≤ charge i)
    (C : ℝ) (hC : 0 ≤ C) (hbudget : ∀ i, charge i ≤ C * ((i : ℝ) + 1) * 2 ^ i)
    (m : ℕ) (haccept : ∀ i ≥ m, (3 / 4 : ℝ) ≤ p i) :
    expectedCharge p charge ≤ ENNReal.ofReal (C * (2 : ℝ) ^ m * (3 * (m : ℝ) + 4)) := by
  have hpre : chargedThrough p charge m ≤ C * (m : ℝ) * 2 ^ m := by
    unfold chargedThrough
    calc
      _ ≤ ∑ i ∈ Finset.range m, C * (m : ℝ) * (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : (i : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        calc
          _ ≤ charge i := mul_le_of_le_one_left (hcharge i) (reach_probability_bounds p hp i).2
          _ ≤ C * ((i : ℝ) + 1) * 2 ^ i := hbudget i
          _ ≤ _ := by gcongr
      _ = C * (m : ℝ) * ((2 : ℝ) ^ m - 1) := by rw [← Finset.mul_sum, sum_two]
      _ ≤ _ := by gcongr; linarith
  have hterm (j : ℕ) :
      reachProbability p (m + j) * charge (m + j) ≤
        C * 2 ^ m * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ j + (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
    calc
      _ ≤ (1 / 4 : ℝ) ^ j * (C * ((↑(m + j) : ℝ) + 1) * 2 ^ (m + j)) :=
        mul_le_mul (reach_probability_geometric p hp m haccept j) (hbudget (m + j))
          (hcharge _) (by positivity)
      _ = C * 2 ^ m * (((m : ℝ) + 1) + j) * ((1 / 4 : ℝ) ^ j * 2 ^ j) := by
        rw [pow_add, Nat.cast_add]
        ring
      _ = _ := by
        rw [← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
        ring
  have htail (n : ℕ) :
      (∑ j ∈ Finset.range n, reachProbability p (m + j) * charge (m + j)) ≤
        C * 2 ^ m * (2 * (m : ℝ) + 4) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n,
          C * 2 ^ m * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ j + (j : ℝ) * (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = C * 2 ^ m * (((m : ℝ) + 1) * (2 - 2 * (1 / 2 : ℝ) ^ n) +
           (2 - (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_half, sum_weighted_half]
      _ ≤ _ := by
        have hA : (2 - 2 * (1 / 2 : ℝ) ^ n) ≤ 2 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
        have hB : 2 - (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n ≤ 2 :=
          sub_le_self _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := add_le_add (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (m : ℝ) + 1)) hB
        linarith
  apply iSup_le
  intro n
  apply ENNReal.ofReal_le_ofReal
  have hpad : chargedThrough p charge n ≤ chargedThrough p charge (m + n) := by
    rw [Nat.add_comm m n, chargedThrough, chargedThrough, Finset.sum_range_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (reach_probability_bounds p hp _).1 (hcharge _))
  refine hpad.trans ?_
  have hsplit : chargedThrough p charge (m + n) = chargedThrough p charge m +
      ∑ j ∈ Finset.range n, reachProbability p (m + j) * charge (m + j) := by
    simp only [chargedThrough, Finset.sum_range_add]
  rw [hsplit]
  calc
    _ ≤ _ := add_le_add hpre (htail n)
    _ = _ := by ring

/-- Summing bad acceptance probabilities across the reached stages pays at most
the sum of the allotted confidence errors. -/
theorem expected_charge_dyadic_error_le (p bad : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hbad : ∀ i, 0 ≤ bad i) (confidence : ℕ)
    (herror : ∀ i, bad i ≤ (1 / 2 : ℝ) ^ (confidence + i + 2)) :
    expectedCharge p bad ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (confidence + 1)) := by
  apply iSup_le
  intro n
  apply ENNReal.ofReal_le_ofReal
  unfold chargedThrough
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (confidence + 2) * (1 / 2 : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← pow_add, show confidence + 2 + i = confidence + i + 2 by omega]
      exact (mul_le_of_le_one_left (hbad i) (reach_probability_bounds p hp i).2).trans (herror i)
    _ = (1 / 2 : ℝ) ^ (confidence + 2) * (2 - 2 * (1 / 2 : ℝ) ^ n) := by
      rw [← Finset.mul_sum, sum_half]
    _ ≤ (1 / 2 : ℝ) ^ (confidence + 2) * 2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by rw [show confidence + 2 = (confidence + 1) + 1 by omega, pow_succ]; ring

end Qatlib.Papers.VarTimeAmpAmp10.Estimate
