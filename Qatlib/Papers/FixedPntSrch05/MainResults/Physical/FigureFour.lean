/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CrossoverRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rational certificate for the annotated intersection in Figure 4

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- A strict enclosure for ε_a in Figure 4, whose budget is four. -/
theorem abscissa :
    4962116604524047 / 10^16 < crossover 2 ∧ crossover 2 < 4962116604524048 / 10^16 := by
  constructor
  · rw [← worse (by norm_num : (0:ℝ) ≤ 4962116604524047 / 10^16)]
    rw [rival,eq_nine (by norm_num),quotient (by norm_num)]
    norm_num
  · rw [← better (by norm_num : (0:ℝ) ≤ 4962116604524048 / 10^16)]
    rw [rival,eq_nine (by norm_num),quotient (by norm_num)]
    norm_num

/-- Monotonicity of the expected cost as failures become more likely. -/
theorem balanced_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    balanced x n ≤ balanced y n := by
  unfold balanced
  linarith only [monotone hx hy (2*n)]

/-- Both algorithms have the enclosed mean at this root. The classical
algorithm has eight tested draws even though the horizontal budget is four. -/
theorem ordinate :
    balanced (crossover 2) 3 = series (crossover 2) 8 ∧
    1977664543758633 / 10^15 < balanced (crossover 2) 3 ∧
    balanced (crossover 2) 3 < 1977664543758634 / 10^15 := by
  refine ⟨(unique (location 2).1.1.le 2).mpr rfl,?_,?_⟩
  · refine lt_of_lt_of_le ?_ (balanced_mono _ (by norm_num) abscissa.1.le)
    rw [eq_nine (by norm_num)]
    norm_num
  · refine lt_of_le_of_lt (balanced_mono _ (location 2).1.1.le abscissa.2.le) ?_
    rw [eq_nine (by norm_num)]
    norm_num

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
