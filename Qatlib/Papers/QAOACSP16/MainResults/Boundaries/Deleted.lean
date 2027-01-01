/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Average
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Deleting a marked coefficient from each mixer expansion

The deleted readout is independent of its own coefficient. A second
deletion captures the sensitivity to each of the other coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k D : ℕ}
  (A : Drive V P m) (β γ : ℝ)

/-- Sum all mixer terms with the marked coefficient absent. -/
def deleted (i : Fin m) (ω : Fin m → P) :=
  ∑ F ∈ (A.support i).powerset,
    response A γ (A.rest i F) ω (A.support i) (weight β (A.support i) F)

/-- The same statistic with one further coordinate omitted. -/
def twice (i j : Fin m) (ω : Fin m → P) :=
  ∑ F ∈ (A.support i).powerset,
    response A γ ((A.rest i F).erase j) ω (A.support i) (weight β (A.support i) F)

/-- This statistic is independent of its marked input. -/
theorem deleted_free (i : Fin m) : ignores {i} (deleted A β γ i) := by
  intro x y
  exact Finset.sum_congr rfl fun F _ =>
    response_ignores A γ (A.rest i F) (Finset.notMem_erase _ _) _ _ x y

/-- The twice-deleted statistic ignores both specified coordinates. -/
theorem twice_free (i j : Fin m) :
    ignores {i} (twice A β γ i j) ∧ ignores {j} (twice A β γ i j) := by
  constructor
  · intro x y
    exact Finset.sum_congr rfl fun F _ =>
      response_ignores A γ ((A.rest i F).erase j)
        (fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2) _ _ x y
  intro x y
  exact Finset.sum_congr rfl fun F _ =>
    response_ignores A γ ((A.rest i F).erase j) (Finset.notMem_erase _ _) _ _ x y

omit [Fintype V] [DecidableEq V] in
/-- The total number of mixer branches is bounded by arity. -/
theorem branches {i : Fin m} (hw : (A.support i).card ≤ k) :
    ((A.support i).powerset.card : ℝ) ≤ (2:ℝ)^k := by
  rw [Finset.card_powerset]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hw

omit [Fintype V] in
/-- The squared angle pays for all incidences, even as D grows. -/
theorem rest_bound (hd : A.degree D) (hs : D * γ^2 ≤ 1) {i : Fin m}
    (hw : (A.support i).card ≤ k) {F : Finset V} (hf : F ∈ (A.support i).powerset) :
    ((A.rest i F).card : ℝ) * γ^2 ≤ k := by
  have h₀ := (Finset.card_le_card (Finset.mem_powerset.mp hf)).trans hw
  have h : ((A.rest i F).card : ℝ) ≤ k * (D:ℝ) := by
    exact_mod_cast (A.rest_size hd i F).trans (Nat.mul_le_mul_right _ h₀)
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hs

variable [DecidableEq P]

/-- Bias coefficient for the whole deleted readout. -/
def bias (k : ℕ) := (2:ℝ)^k * k

/-- An average input response of size at most a constant times γ. -/
theorem bias_bound (ha : A.bounded) (hc : A.centered) (hd : A.degree D)
    (hs : D * γ^2 ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1) {i : Fin m}
    (hw : (A.support i).card ≤ k) :
    |A.samples.expect (deleted A β γ i)| ≤ bias k * γ := by
  unfold deleted
  rw [Avg.collect A.samples (A.support i).powerset (fun F x =>
    response A γ (A.rest i F) x (A.support i) (weight β (A.support i) F))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ (A.support i).powerset, (k:ℝ) * γ := by
      apply Finset.sum_le_sum
      intro F hF
      apply (average_small A γ _ ha hc hγ hg (A.active i) (Estimate.weight_unit _ _ _)).trans
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rest_bound A γ hd hs hw hF) hγ
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, bias, mul_assoc]
      exact mul_le_mul_of_nonneg_right (branches A hw) (by positivity)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
