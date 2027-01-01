/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.StrictCaps
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.TwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact threshold equality separating the two editions

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- Halving the initial bound and cubing it gives a demand of three. -/
theorem three : demand (1/2) (1/8) = 3 := by
  rw [demand,show (1/8:ℝ) = (1/2)^3 by norm_num,Real.log_pow,
    mul_div_cancel_right₀ _ (log_neg (by norm_num) (by norm_num)).ne]
  norm_num

/-- The budgets printed for the non-strict tolerance. -/
theorem printed :
    anyDepth 3 = 1 ∧ depth 3 = 1 ∧ phase 3 = 1 ∧ classical 3 = 2 := by
  have ha : anyDepth 3 = 1 := by
    have ht := least 3 1
    have hl := least 3 0
    norm_num at ht hl
    omega
  have hm : depth 3 = 1 := by
    have ht := least_depth (by norm_num : (0:ℝ) < 3) 1
    have hl := least_depth (by norm_num : (0:ℝ) < 3) 0
    norm_num at ht hl
    omega
  have hc : classical 3 = 2 := by
    have ht := least_classical 3 2
    have hl := least_classical 3 1
    norm_num at ht hl
    omega
  exact ⟨ha,hm,by rw [phase,hm]; decide,hc⟩

/-- The actual strict budgets for the very same tolerance. -/
theorem corrected :
    nextAny 3 = 2 ∧ nextDepth 3 = 2 ∧ queries (nextDepth 3) = 4 ∧
      nextClassical 3 = 3 := by
  have ha : nextAny 3 = 2 := by
    have ht := first_strict (by norm_num : (1:ℝ) ≤ 3) 2
    have hl := first_strict (by norm_num : (1:ℝ) ≤ 3) 1
    norm_num at ht hl
    omega
  have hm : nextDepth 3 = 2 := by
    have ht := first_strict_depth (by norm_num : (1:ℝ) ≤ 3) 2
    have hl := first_strict_depth (by norm_num : (1:ℝ) ≤ 3) 1
    norm_num at ht hl
    omega
  have hc : nextClassical 3 = 3 := by
    have ht := first_strict_classical (by norm_num : (1:ℝ) ≤ 3) 3
    have hl := first_strict_classical (by norm_num : (1:ℝ) ≤ 3) 2
    norm_num at ht hl
    omega
  exact ⟨ha,hm,by rw [hm]; decide,hc⟩

/-- Every printed budget attains equality, so none implements strict
inequality for the stated upper bound. -/
theorem equality_case :
    let x := demand (1/2) (1/8)
    (1/2:ℝ)^(2*anyDepth x+1) = 1/8 ∧ (1/2:ℝ)^(2*phase x+1) = 1/8 ∧
      (1/2:ℝ)^(classical x+1) = 1/8 := by
  norm_num [three,printed.1,printed.2.2.1,printed.2.2.2]

open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed

/-- A concrete normalized two-item experiment witnesses the failure
of strict inequality and the success of the corrected cap. -/
theorem circuit_example :
    let x := demand (1/2) (1/8)
    let err := experiment
      (id : Bool → Bool) (1/2) (tilt (1-1/2)) false
    err (anyDepth x) false = 1/8 ∧ err (nextAny x) false < 1/8 := by
  have hh : 1/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  dsimp only
  rw [Cost.realized hh hh,Cost.realized hh hh,three,printed.1,corrected.1]
  norm_num

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
