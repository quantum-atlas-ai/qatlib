/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalSchedule

@[expose] public section

/-!
# Actual charges over the repeated interaction schedule

The cutoff is evaluated at the precision paid to one collision. The
small-time formula includes integer rounding. It applies independently
of the dimensions of the individual label registers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget

variable {D L m : ℕ} {K : Fin m → ℕ}

/-- Exact short-pulse cutoff as a function of the allocated precision. -/
def shortDegree (η : ℝ) :=
  max 4 (⌈3 * jaLogBudget (target η) / Real.log (1 + jaLogBudget (target η))⌉₊ + 1)

theorem short_degree {s η : ℝ} (he : 0 < η) (hs : 2 * |s| ≤ 1) :
    degree s η = shortDegree η :=
  jaCount_small_time _ (target_pos he) _ (by positivity) hs

theorem query_bound (α τ : ℝ) {η : ℝ} (he : 0 < η) :
    (queries α τ η : ℝ) ≤ 27 * (44 * jaIdealShape (2 * |α * τ|) (target η) + 1) := by
  have hq : queries α τ η ≤ calls (α * τ) η := by
    unfold queries
    split
    · exact Nat.zero_le _
    · exact le_rfl
  refine (Nat.cast_le.mpr hq).trans ?_
  unfold calls
  push_cast
  linarith only [(degree_bounds (α * τ) he).2.2.2.2]

/-- Exact totals for variable label sizes with both query directions. -/
theorem totals (n : ℕ) (w : ∀ i, Word D L (K i)) (α : Fin m → ℝ) (τ η : ℝ)
    (hq : ∀ i, adjointQueryCount (w i) = queries (α i) τ η)
    (hg : ∀ i, adjointGateCount (w i) = gates (α i) τ η) :
    charge n (fun i => adjointQueryCount (w i)) = n * ∑ i, queries (α i) τ η ∧
    charge n (fun i => adjointGateCount (w i)) = n * ∑ i, gates (α i) τ η ∧
    charge n (fun i => 2 * adjointQueryCount (w i)) = 2 * n * ∑ i, queries (α i) τ η := by
  simp only [charge_eq, hq, hg, ← Finset.mul_sum]
  exact ⟨trivial,trivial,by ring⟩

theorem short_totals (n : ℕ) (w : ∀ i, Word D L (K i)) (α : Fin m → ℝ) (τ : ℝ)
    {η : ℝ} (he : 0 < η) (hs : ∀ i, 2 * |α i * τ| ≤ 1)
    (hq : ∀ i, adjointQueryCount (w i) = queries (α i) τ η) :
    charge n (fun i => adjointQueryCount (w i)) ≤ m*n*(27 * (4 * shortDegree η + 1)) := by
  apply charge_le
  intro i
  rw [hq, queries]
  split
  · exact Nat.zero_le _
  · rw [calls, short_degree he (hs i)]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
