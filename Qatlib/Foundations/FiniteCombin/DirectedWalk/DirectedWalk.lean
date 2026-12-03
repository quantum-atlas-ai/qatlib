/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Nat.Lemmas

/-! Directed walks with exact length and the two-leg lower bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCombin.DirectedWalk

@[expose] public section

/-- Exact lengths of walks in a directed support graph. -/
inductive Walk {Vertex : Type} (edge : Vertex → Vertex → Prop) :
    Nat → Vertex → Vertex → Prop where
  | nil (x : Vertex) : Walk edge 0 x x
  | cons {n : Nat} {x y z : Vertex} :
      edge x y → Walk edge n y z → Walk edge (n + 1) x z

/-- Concatenating the two legs through a defect produces a walk. -/
theorem walk_append {Vertex : Type} {edge : Vertex → Vertex → Prop}
    {m n : Nat} {x s z : Vertex} (first : Walk edge m x s) (second : Walk edge n s z) :
    Walk edge (m + n) x z := by
  induction first with
  | nil => simpa using second
  | cons hx _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hx (ih second)

/-- The total length of two walks through a fixed vertex is at least the
sum of the two required leg lengths. -/
theorem two_leg_bound {Vertex : Type} {edge : Vertex → Vertex → Prop}
    {m n leftDist rightDist : Nat} {source defect port : Vertex}
    (leftGate : ∀ k, Walk edge k source defect → leftDist ≤ k)
    (rightGate : ∀ k, Walk edge k defect port → rightDist ≤ k)
    (first : Walk edge m source defect) (second : Walk edge n defect port) :
    leftDist + rightDist ≤ m + n :=
  Nat.add_le_add (leftGate m first) (rightGate n second)

end
end Qatlib.Foundations.FiniteCombin.DirectedWalk
