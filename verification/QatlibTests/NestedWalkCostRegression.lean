/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.WalkSearch.NestedWalkCost

set_option warningAsError true

open Qatlib.Concepts.WalkSearch.NestedWalkCost

namespace QatlibTests.NestedWalkCostRegression

private def outer : Walk ℕ ℕ ℕ Unit ℕ where
  setup n := ⟨n, 11⟩
  update db move := ⟨db + move, 2⟩
  check _ _ := ⟨0, 100⟩

private def inner : Walk ℕ ℕ ℕ ℕ Bool where
  setup n := ⟨n + 1, 7⟩
  update db move := ⟨db + move, 3⟩
  check db key := ⟨decide (key ≤ db), 5⟩

private def localPlan (_ : ℕ) (_ : Unit) : Plan ℕ ℕ ℕ Bool ℕ :=
  .update 2 (.check 5 fun accepted => .finish fun db => if accepted then db else db + 100)

private def globalPlan : Plan ℕ ℕ Unit ℕ (ℕ × ℕ) :=
  .check () fun first => .update first (.check () fun second => .finish fun db => (db, second))

example :
    globalPlan.execute (outer.nestCheck inner (fun db _ => inner.setup db) localPlan) 4 =
      ⟨(11, 14), 43⟩ := rfl

example :
    globalPlan.execute (outer.nestCheck inner (fun db _ => ⟨db, 0⟩) localPlan) 4 =
      ⟨(10, 12), 29⟩ := rfl

example :
    (globalPlan.execute (outer.nestCheck inner (fun db _ => ⟨db, 0⟩) localPlan) 4).queries ≤ 29 := by
  have houter : outer.Respects ⟨11, 2, 100⟩ :=
    ⟨fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have hinner : inner.Respects ⟨7, 3, 5⟩ :=
    ⟨fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have hlocal : ∀ db key, (localPlan db key).Within 1 1 :=
    fun _ _ => .update 2 (.check 5 fun _ => .finish _ 0 0)
  have hglobal : globalPlan.Within 1 2 :=
    .check () fun first => .update first (.check () fun _ => .finish _ 0 0)
  exact Plan.nested_cached_queries_le outer inner (fun db _ => db) localPlan
    ⟨11, 2, 100⟩ ⟨7, 3, 5⟩ houter hinner hlocal hglobal 4

end QatlibTests.NestedWalkCostRegression
