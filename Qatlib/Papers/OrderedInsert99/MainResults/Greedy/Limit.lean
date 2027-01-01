/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Contraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of the actual greedy success probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}


open Filter Topology

theorem contraction_nonneg (n : ℕ) [NeZero n] : 0 ≤ 1 - (n:ℝ)⁻¹ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)

theorem contraction_lt (n : ℕ) [NeZero n] : 1 - (n:ℝ)⁻¹ < 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact sub_lt_self _ (by positivity)

/-- A finite upper bound on failure, also valid for a one-position list. -/
theorem failure (n t : ℕ) [NeZero n] :
    1 - prob n t ≤ (1 - (n:ℝ)⁻¹)^(t+1) := by
  induction t with
  | zero => simp [probability, initial, one_div]
  | succ t ih =>
    exact (contract n t).trans ((mul_le_mul_of_nonneg_left ih (contraction_nonneg n)).trans_eq
      (pow_succ' _ _).symm)

theorem limit (n : ℕ) [NeZero n] : Tendsto (prob n) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (contraction_nonneg n) (contraction_lt n)
  have hz : Tendsto (fun t : ℕ => 1 - prob n t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.comp (tendsto_add_atTop_nat 1)) ?_ ?_
    · exact fun t => sub_nonneg.mpr (unit_bound n t)
    · exact fun t => failure n t
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz

theorem strictly_until_one (n t : ℕ) [NeZero n] (h : prob n t < 1) :
    prob n t < prob n (t+1) := by
  have he := mul_lt_of_lt_one_left (sub_pos.mpr h) (contraction_lt n)
  linarith only [he, contract n t]

theorem stays_one (n t : ℕ) [NeZero n] (h : prob n t = 1) :
    ∀ u ≥ t, prob n u = 1 :=
  fun u hu => le_antisymm (unit_bound n u) (h.ge.trans (monotone n hu))

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
