/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BKFermion17.CycleBasis.OrientedSplice
import Mathlib.Tactic.FinCases

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.BKFermion17.GraphWords
open Qatlib.Papers.BKFermion17.CycleBasis

private def twoTriangles : IndexedGraph 4 5 where
  left := ![0, 1, 0, 2, 0]
  right := ![1, 2, 2, 3, 3]
  ordered := by intro i; fin_cases i <;> decide
  simple := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

private def shared : EdgeStep 5 := ⟨2, true⟩

example : shared.source twoTriangles = 2 ∧ shared.target twoTriangles = 0 :=
  ⟨rfl, rfl⟩

example :
    cycleWordOperator twoTriangles [⟨0, false⟩, ⟨1, false⟩, shared] *
        cycleWordOperator twoTriangles [shared.reverse, ⟨3, false⟩, ⟨4, true⟩] =
      cycleWordOperator twoTriangles [⟨0, false⟩, ⟨1, false⟩, ⟨3, false⟩, ⟨4, true⟩] :=
  cycleWordOperator_splice twoTriangles [⟨0, false⟩, ⟨1, false⟩] [⟨3, false⟩, ⟨4, true⟩] shared
