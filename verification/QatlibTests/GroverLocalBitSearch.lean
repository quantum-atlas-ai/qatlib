/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroverSearch97.MainResults.LocalBitSearch

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverSearch97.MainResults

noncomputable section

example :
    ∃ k : ℕ, k < 2 ∧ QueryCount (localBitSearch 2 k) = k ∧
      GateCount (localBitSearch 2 k) ≤ (34 * k + 1) * 2 + 2 ∧
      ∀ w : Reg 2, (1 / 2 : ℝ) < MeasureProb
        (Run (localMembershipOracle 2 w) (localBitSearch 2 k) (localBitInput 2))
        (localBitReadout 2 w) := by
  obtain ⟨k, hk, _, hquery, hgate, _, _, hrun⟩ :=
    corrected_local_bit_search 2 (Nat.le_refl 2)
  have hsqrt : Real.sqrt (2 ^ 2 : ℝ) = 2 := Real.sqrt_sq (by norm_num)
  rw [hsqrt] at hk
  exact ⟨k, by exact_mod_cast hk, hquery, hgate, fun w => (hrun w).2.2⟩
