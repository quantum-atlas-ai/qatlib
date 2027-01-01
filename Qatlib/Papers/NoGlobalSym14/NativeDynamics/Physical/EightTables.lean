/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.EightCount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two explicit Latin squares of order eight

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- A small example selected by comparing line histograms. -/
def seedEntry : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,2,7,3,5,6,1,4],
   ![4,6,1,0,3,2,7,5],
   ![7,0,3,2,1,4,5,6],
   ![3,1,6,5,4,0,2,7],
   ![2,3,0,6,7,5,4,1],
   ![6,4,5,1,2,7,3,0],
   ![5,7,2,4,6,1,0,3],
   ![1,5,4,7,0,3,6,2]]

/-- Column occupied by a given symbol in a row of the example. -/
def seedRow : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,6,1,3,7,4,5,2],
   ![3,2,5,4,0,7,1,6],
   ![1,4,3,2,5,6,7,0],
   ![5,1,6,0,4,3,2,7],
   ![2,7,0,1,6,5,3,4],
   ![7,3,4,6,1,2,0,5],
   ![6,5,2,7,3,0,4,1],
   ![4,0,7,5,2,1,6,3]]

/-- Row occupied by a given symbol in a column of the example. -/
def seedCol : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,7,4,3,1,6,5,2],
   ![2,3,0,4,5,7,1,6],
   ![4,1,6,2,7,5,3,0],
   ![1,5,2,0,6,3,4,7],
   ![7,2,5,1,3,0,6,4],
   ![3,6,1,7,2,4,0,5],
   ![6,0,3,5,4,2,7,1],
   ![5,4,7,6,0,1,2,3]]

/-- The four inverse identities certify the Latin property. -/
def seed : Table (Fin 8) where
  entry := seedEntry
  row := seedRow
  col := seedCol
  read_row := by decide
  read_col := by decide
  find_row := by decide
  find_col := by decide

/-- Bitwise addition on three bits, with every translation self-inverse. -/
def binaryEntry : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,1,2,3,4,5,6,7],
   ![1,0,3,2,5,4,7,6],
   ![2,3,0,1,6,7,4,5],
   ![3,2,1,0,7,6,5,4],
   ![4,5,6,7,0,1,2,3],
   ![5,4,7,6,1,0,3,2],
   ![6,7,4,5,2,3,0,1],
   ![7,6,5,4,3,2,1,0]]

/-- The second Latin square, with all cell scores equal to seven. -/
def binary : Table (Fin 8) where
  entry := binaryEntry
  row := binaryEntry
  col := binaryEntry
  read_row := by decide
  read_col := by decide
  find_row := by decide
  find_col := by decide

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
