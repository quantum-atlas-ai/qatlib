/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MinorClosed10.MainResults.FourCycleDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open SimpleGraph
open Qatlib.Papers.MinorClosed10.MainResults
open Qatlib.Papers.MinorClosed10.MainResults

example : ContainsSubgraph (cycleGraph 4) (⊤ : SimpleGraph (Fin 6)) := by
  apply contains_C4_of_dense
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    show Nat.choose 6 2 = 15 by decide]
  norm_num
  have h : Real.sqrt 6 < 4 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith
