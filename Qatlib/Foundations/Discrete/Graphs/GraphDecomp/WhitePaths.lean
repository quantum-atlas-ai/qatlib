/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Set.Basic

/-!
# White paths in a directed depth-first search transcript

An edge target is discovered before its source finishes. Nested stack
intervals then place every endpoint of an initially white walk inside the
start vertex's interval. The hypotheses describe the search transcript.
Their derivation from a specific DFS implementation is a separate step.
-/

@[expose] public section

namespace Qatlib.Foundations.GraphDecomp

/-- A directed walk whose vertices after the start all satisfy a fixed white predicate. -/
inductive WhiteWalk {V : Type*} (edge : V → V → Prop) (white : V → Prop) : V → V → Prop
  | nil (start : V) : WhiteWalk edge white start start
  | snoc {start u v : V} :
      WhiteWalk edge white start u → edge u v → white v → WhiteWalk edge white start v

/-- Discovery and finish times with the stack nesting and outgoing-edge scan rules. -/
structure DFSIntervals {V : Type*} (edge : V → V → Prop) where
  /-- Time at which a vertex enters the search stack. -/
  discover : V → ℕ
  /-- Time at which a vertex leaves the search stack. -/
  finish : V → ℕ
  /-- Each vertex is discovered before it finishes. -/
  discover_lt_finish : ∀ v, discover v < finish v
  /-- A vertex discovered during another vertex's lifetime finishes within that lifetime. -/
  nested : ∀ ⦃u v⦄, discover u ≤ discover v → discover v < finish u → finish v ≤ finish u
  /-- Before popping a vertex, the search has discovered each of its outgoing neighbors. -/
  checked_target : ∀ ⦃u v⦄, edge u v → discover v < finish u

namespace DFSIntervals

variable {V : Type*} {edge : V → V → Prop} (trace : DFSIntervals edge)

/-- Vertices that are still white immediately after the start is discovered. -/
def InitiallyWhite (start v : V) : Prop :=
  trace.discover start < trace.discover v

/-- The vertices whose search intervals are active at the given time. -/
def stackAt (time : ℕ) : Set V :=
  {v | trace.discover v ≤ time ∧ time < trace.finish v}

/-- The lifetime of the second vertex lies inside the first lifetime. -/
def ContainsInterval (u v : V) : Prop :=
  trace.discover u ≤ trace.discover v ∧ trace.finish v ≤ trace.finish u

/-- The edge-scan rule and nesting keep every initially white walk within
the start vertex's search interval. -/
theorem containsInterval_of_whiteWalk {start target : V}
    (walk : WhiteWalk edge (trace.InitiallyWhite start) start target) :
    trace.ContainsInterval start target := by
  induction walk with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | snoc _ hedge hwhite ih =>
    have hfirst : trace.discover start ≤ trace.discover _ := Nat.le_of_lt hwhite
    have hbefore := (trace.checked_target hedge).trans_le ih.2
    exact ⟨hfirst, trace.nested hfirst hbefore⟩

/-- When the endpoint of an initially white walk is discovered, its start is
still on the search stack. -/
theorem mem_stackAt_of_whiteWalk {start target : V}
    (walk : WhiteWalk edge (trace.InitiallyWhite start) start target) :
    start ∈ trace.stackAt (trace.discover target) := by
  have h := trace.containsInterval_of_whiteWalk walk
  exact ⟨h.1, (trace.discover_lt_finish target).trans_le h.2⟩

end DFSIntervals

end Qatlib.Foundations.GraphDecomp
