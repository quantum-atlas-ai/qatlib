/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KDistinctness11.MainResults.SubtupleSampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! A strict consumer checks a class with a member that must be excluded. -/

set_option warningAsError true

open Qatlib.Papers.KDistinctness11.MainResults

namespace QatlibTests.KDistinctness11Subtuples

example : (((Finset.range 4).powersetCard 2).filter
    (fun S => S ∩ ({0, 1} : Finset ℕ) = {0})).card = 2 := by
  calc
    _ = ((Finset.range 4).card - ({0, 1} : Finset ℕ).card).choose
        (2 - ({0} : Finset ℕ).card) :=
      card_loading_with_subtuple (Finset.range 4) {0, 1} {0} 2
        (by decide) (by decide) (by decide)
    _ = 2 := by decide

example :
    ((∑ S ∈ (Finset.range 4).powersetCard 2,
        if S ∩ ({0, 1} : Finset ℕ) = {0} then (1 : ℝ) else 0) / 6) = 1 / 3 := by
  have h := (uniform_subtuple_expectation (Finset.range 4) 2 1
    {(({0, 1} : Finset ℕ), ({0} : Finset ℕ))} (by decide) (by decide) (by
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst c
      decide)).2
  simp only [Finset.sum_singleton, Finset.card_powersetCard, Finset.card_range,
    show Nat.choose 4 2 = 6 by decide, show ({0, 1} : Finset ℕ).card = 2 by decide,
    show Nat.choose (4 - 2) (2 - 1) = 2 by decide, Nat.cast_ofNat] at h
  exact h.trans (by norm_num)

end QatlibTests.KDistinctness11Subtuples
