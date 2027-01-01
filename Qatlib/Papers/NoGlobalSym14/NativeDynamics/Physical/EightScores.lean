/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.EightTables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kernel checks of all 128 cell scores

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- Intercalate counts in the first table, subject to independent verification. -/
def grid : Fin 8 → Fin 8 → ℕ :=
  ![![0,3,2,2,1,2,5,3],
   ![3,3,5,0,2,2,1,0],
   ![0,1,4,2,3,3,4,1],
   ![1,2,1,1,1,1,2,1],
   ![1,3,1,0,0,2,3,2],
   ![1,3,2,2,2,1,4,3],
   ![0,1,2,1,1,1,2,2],
   ![2,2,3,0,2,2,1,2]]

/-- Verify all entries of the score grid from the original table. -/
theorem seed_test : ∀ a b, test8 seed a b = grid a b := by decide

/-- For the binary square every other row makes an intercalate. -/
theorem binary_test : ∀ a b, test8 binary a b = 7 := by decide

/-- The first square never attains the score of the binary square. -/
theorem grid_lt : ∀ a b, grid a b < 7 := by decide

/-- No line in the first square has an occurrence of score seven. -/
theorem seed_zero (i : Fin 3) (a : Fin 8) :
    hist (board seed) i a 7 = 0 := by
  rw [checked_freq seed_test]
  simp [freq8,sum8,(grid_lt _ _).ne]

/-- All lines in the binary square have the same histogram. -/
theorem binary_hist (i : Fin 3) (a : Fin 8) (d : ℕ) :
    hist (board binary) i a d = if d = 7 then 8 else 0 :=
  constant_freq binary_test i a d

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
