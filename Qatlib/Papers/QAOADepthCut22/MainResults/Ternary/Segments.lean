/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Stored

@[expose] public section

/-!
# Partitioning a ternary scan into independent prefix computations

A saved response contains all data needed by its parent. Equality
checks on the leaves therefore compose to an exact check on the
original, unpartitioned scan.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Checkpoint

/-- A partially traversed branch, with induced fields and current boundary. -/
structure Segment where
  /-- Rotation and interaction coefficients. -/
  d : Drive Ball
  /-- Accumulated fields. -/
  u : ℕ → Field Ball
  /-- The current real boundary vector. -/
  v : Four Ball

/-- Start at the folded unmatched branch of column t+1. -/
def beginAt (C : Coefficients) (t : ℕ) : Segment :=
  ⟨drive C,(drive C).shift (initial C) t false,top C t⟩

namespace Segment

variable (S : Segment)

/-- Save precisely the visible coordinates of an unpartitioned prefix. -/
def run (n : ℕ) : Record := save n (S.d.scan n S.u S.v)

/-- Visit one child, where none denotes a pair of equal signs. -/
def child (n : ℕ) (b : Option Bool) : Segment :=
  let w := S.v.rotate (S.d.c n) (S.d.s n)
  match b with
  | none => ⟨S.d,S.u,w.aligned (S.u n)⟩
  | some false => ⟨S.d,S.d.shift S.u n false,w.pos (S.d.half (S.u n).l)⟩
  | some true => ⟨S.d,S.d.shift S.u n true,w.neg (S.d.half (S.u n).r)⟩

/-- Exact composition rule on finite child responses. -/
def combine (n : ℕ) (x y z : Record) : Record :=
  let w := S.v.rotate (S.d.c n) (S.d.s n)
  save (n+1) (Drive.gather n w (S.d.c n) (S.d.s n) (S.u n)
    (S.d.half (S.u n).l) (S.d.half (S.u n).r)
    (restore x) (restore y) (restore z))

/-- One checked record for each smaller branch proves equality for
the complete prefix. -/
theorem partition (n : ℕ) :
    S.run (n+1) = S.combine n ((S.child n none).run n)
      ((S.child n (some false)).run n) ((S.child n (some true)).run n) := by
  rw [run,Drive.scan]
  exact join _ _ _ _ _ _ _ _ _ _

end Segment

/-- Discharge an original transcript check using a verified partition
and a verified coefficient list. -/
theorem checked {T : Table} {p t : ℕ} {C : Coefficients}
    (hC : C = coefficients T p) (ht : t < p)
    (h : T.Replays t (restore ((beginAt C t).run t))) :
    T.Replays t (T.root t) := by
  subst C
  rw [← root_eq T ht]
  exact replay h

end Checkpoint

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
