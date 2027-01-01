/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.AllLengths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The leading insertion cost and its finite padding error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


open Filter Topology
open Real (logb)

/-- Leading coefficient when the number of gaps is measured in bits. -/
def rate : ℝ := 3 / logb 2 52

/-- The comparison count for a positive number of gaps. -/
def cost (n : ℕ) : ℕ := 3 * Nat.clog 52 n

theorem log_change (x : ℝ) : rate * logb 2 x = 3 * logb 52 x := by
  have h₁ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log 52 := Real.log_pos (by norm_num)
  unfold rate logb
  field_simp

theorem rate_pos : 0 < rate :=
  div_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))

theorem rate_lt : rate < 53/100 := by
  have ha : (2:ℝ)^300 < 52^53 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^300 < 52^53)
  have h := Real.strictMonoOn_logb (b := 2) (by norm_num)
    (show (2:ℝ)^300 ∈ Set.Ioi 0 from by change 0 < _; positivity)
    (show (52:ℝ)^53 ∈ Set.Ioi 0 from by change 0 < _; positivity) ha
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  unfold rate
  rw [div_lt_iff₀ (Real.logb_pos (by norm_num) (by norm_num))]
  push_cast at h
  linarith

/-- The rounding loss is nonnegative and strictly smaller than one block. -/
theorem rounding (hn : 1 ≤ n) :
    rate * logb 2 n ≤ cost n ∧ (cost n:ℝ) < rate * logb 2 n + 3 := by
  have hx : 0 ≤ logb 52 (n:ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have he : ⌈logb 52 (n:ℝ)⌉₊ = Nat.clog 52 n := by
    simpa using Real.natCeil_logb_natCast 52 n
  rw [log_change, cost, ← he]
  push_cast
  constructor
  · linarith only [Nat.le_ceil (logb 52 (n:ℝ))]
  · linarith only [Nat.ceil_lt_add_one hx]

theorem actual_cost (oracle : Fin n → Bool) (t : Fin (n+1))
    (h : ∀ i, oracle i = decide (i.val < t.val)) :
    findGap base oracle = (t.val, cost (n+1)) := gap oracle t h

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
