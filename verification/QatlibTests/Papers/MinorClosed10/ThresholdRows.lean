/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MinorClosed10.MainResults.SearchModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Actual old edge-count resource-bound domain check

The original header allows delta greater than one, producing a negative
logarithmic cost multiplier. This refutes that literal formal contract,
not the source's small-error algorithm or its asymptotic query rate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Filter
namespace QatlibTests.Papers.MinorClosed10.ThresholdRows
open Qatlib.Papers.MinorClosed10.MainResults.SearchModel

/-- The whole original positive-delta threshold-budget target fails at delta two. -/
theorem thresholdFalse : ¬(∀ (ε : ℝ), 0 < ε → ∀ f : ℕ → ℕ,
    (∀ n, 1 ≤ f n) → ∀ (δ : ℝ), 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        thresholdCost n ε f ≤
          C*Real.sqrt ((n : ℝ)^2/(f n : ℝ))*Real.log (1/δ)) := by
  intro h
  obtain ⟨C, hC, he⟩ := h 1 (by norm_num) (fun _ => 1) (fun _ => le_rfl)
    2 (by norm_num)
  obtain ⟨n, hn, hnp⟩ := (he.and (eventually_ge_atTop 1)).exists
  simp only [Nat.cast_one, div_one] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hnp)
  have hs : 0 < Real.sqrt ((n : ℝ)^2) := Real.sqrt_pos.mpr (pow_pos hnpos 2)
  have hl : Real.log (1/(2 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hneg : C*Real.sqrt ((n : ℝ)^2)*Real.log (1/(2 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hC hs) hl
  exact (not_le_of_gt hneg) ((thresholdNonneg n 1 (fun _ => 1)).trans hn)

end QatlibTests.Papers.MinorClosed10.ThresholdRows
