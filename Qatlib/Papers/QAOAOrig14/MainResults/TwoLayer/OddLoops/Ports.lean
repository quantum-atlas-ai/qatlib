/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Local structure of a connected family of cubic graphs

One cell on each of two tracks consists of a 14-cycle with seven
matching chords and one edge subdivided at a new port. The two
ports are paired across the tracks. The long graphs repeat this
cell, advancing to the next cell at the end of each track.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops

/-- Local position, including the track bit. Position zero is the port. -/
abbrev Local := Bool × Fin 15

/-- Matching chords on the fourteen non-port positions. -/
def chord (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => 0
  | 1 => 6
  | 2 => 11
  | 3 => 8
  | 4 => 13
  | 5 => 10
  | 6 => 1
  | 7 => 12
  | 8 => 3
  | 9 => 14
  | 10 => 5
  | 11 => 2
  | 12 => 7
  | 13 => 4
  | _ => 9

/-- A port is matched across the tracks. All other positions use a chord. -/
def mate (u : Local) : Local :=
  (if u.2 = 0 then !u.1 else u.1,chord u.2)

/-- Local directed moves in forward, backward and matching order. -/
def move (u : Local) (d : Fin 3) : Local :=
  if d = 0 then (u.1,u.2+1) else if d = 1 then (u.1,u.2-1) else mate u

/-- Local facts used to construct the graph and to project short paths. -/
theorem elementary :
    (∀ u : Local, mate (mate u) = u) ∧
    (∀ u : Local, ∀ d, move u d ≠ u) ∧
    (∀ u : Local, ∀ d e, move u d = move u e → d = e) := by
  decide +kernel

/-- Local bipartition after omitting the forward edge out of position 14. -/
def shade (u : Local) : Bool := u.1 ^^ decide (u.2.val % 2 = 0)

/-- Matching edges always cross. The cyclic forward edge is exceptional
only at the last local position. -/
theorem shade_rule :
    (∀ u : Local, shade (mate u) ≠ shade u) ∧
    (∀ u : Local, shade (move u 0) = shade u ↔ u.2 = 14) := by
  decide +kernel

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.OddLoops
