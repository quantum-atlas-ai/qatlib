/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Bases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The precise size of the leading constant in Eq. (40)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}
open Recursion
open Real (logb)

/-- The comparison coefficient of the certified four-query construction. -/
def coefficient : ℝ := rate 605 4

/-- The decimal in Eq. (40) rounded to three places follows from two
strict integer inequalities. -/
theorem decimal : 865/2000 < coefficient ∧ coefficient < 433/1000 := by
  have h := Real.strictMonoOn_logb (b := 2) (by norm_num)
  have h₁ : (605:ℝ)^865 < 2^8000 := by
    exact_mod_cast (by decide +kernel : (605:ℕ)^865 < 2^8000)
  have h₂ : (2:ℝ)^4000 < 605^433 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^4000 < 605^433)
  have hl := h (show (605:ℝ)^865 ∈ Set.Ioi 0 from by change 0 < _; positivity)
    (show (2:ℝ)^8000 ∈ Set.Ioi 0 from by change 0 < _; positivity) h₁
  have hu := h (show (2:ℝ)^4000 ∈ Set.Ioi 0 from by change 0 < _; positivity)
    (show (605:ℝ)^433 ∈ Set.Ioi 0 from by change 0 < _; positivity) h₂
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hl hu
  have hp : 0 < logb 2 605 := Real.logb_pos (by norm_num) (by norm_num)
  unfold coefficient rate
  push_cast at hl hu ⊢
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

/-- The construction improves the leading coefficient beyond both the
previous 52-position base and the half-log benchmark of the introduction. -/
theorem improvement : coefficient < Insertion.rate ∧ coefficient < 1/2 := by
  refine ⟨?_,by linarith [decimal.2]⟩
  rw [coefficient,rate,Insertion.rate]
  push_cast
  have h₁ : 0 < logb 2 605 := Real.logb_pos (by norm_num) (by norm_num)
  have h₂ : 0 < logb 2 52 := Real.logb_pos (by norm_num) (by norm_num)
  rw [div_lt_div_iff₀ h₁ h₂,logb,logb,← mul_div_assoc,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    four_log_52_lt_three_log_605

/-- Agreement with the unrounded source expression at every positive size. -/
theorem formula (x : ℝ) : coefficient * logb 2 x = searchQueryBound x := by
  rw [coefficient,log_change (by decide : 1 < 605),searchQueryBound,logb]
  push_cast
  ring

end Qatlib.Papers.OrderedSearch06.MainResults.Results
