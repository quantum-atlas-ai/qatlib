/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Estimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Verification of all 24 entries at four decimal places
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}



theorem first_decimal_bound (i : Z) : |approx₁ i - decimal printed₁ i| < 49 / 1000000 := by
  fin_cases i <;>
    norm_num [approx₁, impulse, root, diff, minus, fold, center, scaled, seed, d,
      decimal, printed₁, Fin.sub_def, Z]

theorem second_decimal_bound (i : Z) :
    |second center i - decimal printed₂ i| < 49 / 1000000 := by
  fin_cases i <;>
    norm_num [second, impulse, plus, fold, center, scaled, seed, d, decimal, printed₂,
      Fin.neg_def, Z]

theorem precise {x y z : ℝ} (h : |x-y| < 1 / 1000000) (h' : |y-z| < 49 / 1000000) :
    |x-z| < 1 / 20000 := by
  linarith only [abs_sub_le x y z, h, h']

theorem rounds (v : Vec) (h : ∀ j, |v j - center j| ≤ 1 / 1000000000) (i : Z) :
    |first v i - decimal printed₁ i| < 1 / 20000 ∧
    |second v i - decimal printed₂ i| < 1 / 20000 :=
  ⟨precise (first_error v h i) (first_decimal_bound i),
    precise (second_error v h i) (second_decimal_bound i)⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Six
