/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QHamXue25.MainResults.ResidualConvolution
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QHamXue25

example : homotopyResidual (2 : ℤ)
    (quadraticTerm (fun (_ : Unit) j => (j : ℤ) + 1) (fun _ _ => 1)) 2 = -18 := by
  rw [homotopyResidual_closed]
  norm_num [quadraticTerm, Finset.sum_range_succ]

example (r : ℕ → ℤ)
    (h : ∀ n, r n = 2 * (∑ l ∈ Finset.range n, r l) -
      quadraticTerm (fun (_ : Unit) j => (j : ℤ) + 1) (fun _ _ => 1) n) :
    r 2 = -18 := by
  rw [(quadraticResidual_iff_closed 2 (fun (_ : Unit) j => (j : ℤ) + 1)
    (fun _ _ => 1) r).mp h 2]
  norm_num [quadraticTerm, Finset.sum_range_succ]
