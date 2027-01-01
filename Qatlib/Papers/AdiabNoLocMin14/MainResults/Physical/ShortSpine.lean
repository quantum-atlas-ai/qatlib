/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Funnel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why the formulas in section three require at least two steps on each side

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ}


namespace Caterpillar

/-- At ℓ = 1 the outer and inner leaf conditions refer to the same site. Neither
choice produces the center row, and the proposed trial mass is below one. -/
theorem short_spine :
    let outer : ℝ := 11/12 - 1/8
    let inner : ℝ := 1/8
    let b : ℝ := 2/3
    1/outer-1 = 5/19 ∧ 1/inner-1 = 7 ∧ 1/outer-1 ≠ 1/inner-1 ∧
    outer*b = 19/36 ∧ inner*b = 1/12 ∧ outer*b ≠ inner*b ∧
    (∀ a : ℝ, (4-3/4)*b = 2*b+2*(a*b) ↔ a = 5/8) ∧
    outer ≠ 5/8 ∧ inner ≠ 5/8 ∧ 2*b^2 = 8/9 ∧ 2*b^2 < 1 := by
  norm_num
  intro a
  constructor <;> intro h <;> linarith

end Caterpillar

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
