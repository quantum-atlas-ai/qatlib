/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Stability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exceptional exact greedy output for two positions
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



theorem sine_two : sinSum 2 = sqrt 2 := by
  have he : oddIdx 2 = ({1,3} : Finset (Idx 2)) := by decide +kernel
  have h₁ : (1 : Idx 2).val = 1 := by decide
  have h₃ : (3 : Idx 2).val = 3 := by decide
  rw [sinSum, he, sum_pair (by decide : (1:Idx 2) ≠ 3), h₁, h₃]
  push_cast
  rw [show pi*3/(2*2) = pi-pi/4 by ring, Real.sin_pi_sub,
    show pi*1/(2*2) = pi/4 by ring, Real.sin_pi_div_four]
  have ht : 0 < sqrt 2 := by positivity
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  linarith

theorem two_first : prob 2 1 = 1 := by
  rw [first, sine_two, Real.sq_sqrt (by norm_num)]
  norm_num

/-- At two positions the greedy schedule is perfect from the first query.
Thus a blanket claim of never reaching the target needs a size restriction. -/
theorem two_exact (t : ℕ) (ht : 1 ≤ t) : ExactStage 2 t (schedule 2) :=
  (fixed_iff 2 t).mp (stays_one _ _ two_first _ ht)

theorem one_exact (t : ℕ) : ExactStage 1 t (schedule 1) := by
  have h : prob 1 0 = 1 := by simp [probability, initial]
  exact (fixed_iff 1 t).mp (stays_one _ _ h _ (Nat.zero_le _))

theorem unattained_at_zero (hn : 1 < n) : prob n 0 < 1 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let : NeZero n := ⟨by omega⟩
  rw [probability, initial, one_pow, div_lt_iff₀ (by linarith : 0 < (n:ℝ))]
  linarith

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
