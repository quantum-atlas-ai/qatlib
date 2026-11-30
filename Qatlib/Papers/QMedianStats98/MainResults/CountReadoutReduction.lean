/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMedianStats98.MainResults.QueryLowerBound
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From approximate count readout to a two-weight promise

[NayakWu1998], proof of Theorem 1.11
([arXiv v2](https://arxiv.org/pdf/quant-ph/9804066v2#page=11)), turns a successful
approximate count into an accepting event for a designated Hamming weight. Strict
count windows at weights separated by at least twice the tolerance are disjoint.
Filtering the actual terminal outcomes therefore preserves the success probability
on the accepting weight and gives the required error bound on the other weight.
The oracle word is reused unchanged.

The resulting bound uses the first term of the existing query lower bound. The
second term and the expected-cost truncation step require separate arguments.
-/

open scoped BigOperators
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QMedianStats98.MainResults.Model
open Qatlib.Papers.QMedianStats98.MainResults.QueryLowerBound

namespace Qatlib.Papers.QMedianStats98

/-- Use a strict count window as the acceptance event of an unchanged Boolean-oracle experiment. -/
noncomputable def withCountWindow {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (experiment : QueryExperiment n W) (estimate : PolynomialWorkspace (Fin n) W → ℝ)
    (count : ℕ) (delta : ℝ) : QueryExperiment n W := by
  classical
  let window : Finset (PolynomialWorkspace (Fin n) W) :=
    Finset.univ.filter (fun outcome => abs (estimate outcome - (count : ℝ)) < delta)
  exact { experiment with event := window }

/-- Strict windows centered at weights at least twice the tolerance apart are disjoint,
including when their endpoints meet. -/
theorem count_windows_disjoint {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (experiment : QueryExperiment n W) (estimate : PolynomialWorkspace (Fin n) W → ℝ)
    {t u : ℕ} {delta : ℝ} (separated : 2 * delta ≤ |(t : ℝ) - (u : ℝ)|) :
    Disjoint (withCountWindow experiment estimate t delta).event
      (withCountWindow experiment estimate u delta).event := by
  classical
  apply Finset.disjoint_left.mpr
  intro outcome ht hu
  simp only [withCountWindow, Finset.mem_filter, Finset.mem_univ, true_and] at ht hu
  have triangle := abs_sub_le (t : ℝ) (estimate outcome) (u : ℝ)
  rw [abs_sub_comm (t : ℝ) (estimate outcome)] at triangle
  linarith

/-- If the approximate count succeeds on both weights, the readout for the first weight
computes the two-weight promise with the same error. -/
theorem count_window_computes_promise {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (experiment : QueryExperiment n W) (estimate : PolynomialWorkspace (Fin n) W → ℝ)
    {t u : ℕ} {delta error : ℝ} (separated : 2 * delta ≤ |(t : ℝ) - (u : ℝ)|)
    (success : ∀ X : Fin n → Bool, weight X = t ∨ weight X = u →
      1 - error ≤ (withCountWindow experiment estimate (weight X) delta).acceptance X) :
    (withCountWindow experiment estimate t delta).ComputesPromise t u error := by
  classical
  let yes := withCountWindow experiment estimate t delta
  let other := withCountWindow experiment estimate u delta
  let either : QueryExperiment n W := { experiment with event := yes.event ∪ other.event }
  have hd : Disjoint yes.event other.event := count_windows_disjoint experiment estimate separated
  constructor
  · intro X hX
    have h := success X (Or.inl hX)
    rw [hX] at h
    change 1 - error ≤ yes.acceptance X at h
    have upper := (yes.acceptance_range X).2
    change |yes.acceptance X - 1| ≤ error
    rw [abs_of_nonpos (sub_nonpos.mpr upper)]
    linarith
  · intro X hX
    have h := success X (Or.inr hX)
    rw [hX] at h
    change 1 - error ≤ other.acceptance X at h
    have hsum : either.acceptance X = yes.acceptance X + other.acceptance X := by
      simp only [QueryExperiment.acceptance, MeasureProb, either, Finset.sum_union hd]
      rfl
    have upper := (either.acceptance_range X).2
    rw [hsum] at upper
    change |yes.acceptance X| ≤ error
    rw [abs_of_nonneg (yes.acceptance_range X).1]
    linarith

/-- A counting experiment that succeeds on separated weights inherits the explicit first term
of the two-weight query lower bound, with its original oracle query count. -/
theorem approximate_count_query_lower {n t u : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (experiment : QueryExperiment n W) (estimate : PolynomialWorkspace (Fin n) W → ℝ)
    (hn : 0 < n) (ht : t ≤ n) (hu : u ≤ n) (different : t ≠ u)
    {delta error : ℝ} (separated : 2 * delta ≤ |(t : ℝ) - (u : ℝ)|)
    (he0 : 0 ≤ error) (he : error < 1 / 2)
    (success : ∀ X : Fin n → Bool, weight X = t ∨ weight X = u →
      1 - error ≤ (withCountWindow experiment estimate (weight X) delta).acceptance X) :
    Real.sqrt ((1 - 2 * error) * (n : ℝ) / (8 * (Nat.dist t u : ℝ))) / 2 ≤
      (experiment.queries : ℝ) := by
  exact actual_query_first_term hn ht hu different (withCountWindow experiment estimate t delta)
    error he0 he (count_window_computes_promise experiment estimate separated success)

end Qatlib.Papers.QMedianStats98
