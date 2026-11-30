/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Fair aggregate-tight pebble coverings

A node stores the set of colors placed at that vertex. Tightness compares
its total number of pebbles with the total on its proper ancestors, across
all colors, as in [HoyerNeerbekShi2001], Section 4. Every positive even leaf
count has a fair tight covering with half as many pebbles per color as
leaves. A two-color eight-leaf tree improves that ratio. The sharper general
budget and search recurrence are separate results.
-/

@[expose] public section

namespace Qatlib.Foundations.TreeCoverings

/-- A full binary tree with a finite set of colors on each internal vertex. -/
inductive PebbledTree (k : ℕ)
  | leaf
  | fork (colors : Finset (Fin k)) (left right : PebbledTree k)

namespace PebbledTree

variable {k : ℕ}

/-- The number of leaves in the full binary tree. -/
def numLeaves : PebbledTree k → ℕ
  | .leaf => 1
  | .fork _ l r => l.numLeaves + r.numLeaves

/-- Count the pebbles of the given color on the entire tree. -/
def colorTotal (c : Fin k) : PebbledTree k → ℕ
  | .leaf => 0
  | .fork colors l r => (if c ∈ colors then 1 else 0) + l.colorTotal c + r.colorTotal c

/-- The pebble count in one color along each root-to-leaf path, in leaf order. -/
def pathCounts (c : Fin k) : PebbledTree k → List ℕ
  | .leaf => [0]
  | .fork colors l r =>
    (l.pathCounts c ++ r.pathCounts c).map (fun n => n + if c ∈ colors then 1 else 0)

/-- Aggregate tightness, with the total on proper ancestors supplied at the root. -/
inductive TightFrom : ℕ → PebbledTree k → Prop
  | leaf (ancestors : ℕ) : TightFrom ancestors .leaf
  | fork {ancestors : ℕ} {colors : Finset (Fin k)} {l r : PebbledTree k}
      (tight : ancestors = 0 ∨ colors.card = ancestors)
      (left : TightFrom (ancestors + colors.card) l)
      (right : TightFrom (ancestors + colors.card) r) :
      TightFrom ancestors (.fork colors l r)

/-- A two-leaf tree with its chosen colors at the parent. -/
def pairedLeaves (colors : Finset (Fin k)) : PebbledTree k :=
  .fork colors .leaf .leaf

/-- A tree with one more fully colored leaf pair for each unit of the argument. -/
def pairedLeafCover (k : ℕ) : ℕ → PebbledTree k
  | 0 => pairedLeaves Finset.univ
  | n + 1 => .fork ∅ (pairedLeaves Finset.univ) (pairedLeafCover k n)

/-- The paired covering has two leaves per pair. -/
theorem pairedLeafCover_numLeaves (k n : ℕ) :
    (pairedLeafCover k n).numLeaves = 2 * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairedLeafCover, pairedLeaves, numLeaves] at ⊢
    change 2 + (pairedLeafCover k n).numLeaves = _
    omega

/-- Each chosen color assigns exactly one pebble to every path. -/
theorem pairedLeafCover_path_one (c : Fin k) (n : ℕ) :
    ∀ count ∈ (pairedLeafCover k n).pathCounts c, count = 1 := by
  induction n with
  | zero => simp [pairedLeafCover, pairedLeaves, pathCounts]
  | succ n ih =>
    simpa [pairedLeafCover, pairedLeaves, pathCounts] using ih

/-- Every color uses one pebble per pair, so the covering is fair. -/
theorem pairedLeafCover_colorTotal (c : Fin k) (n : ℕ) :
    (pairedLeafCover k n).colorTotal c = n + 1 := by
  induction n with
  | zero => simp [pairedLeafCover, pairedLeaves, colorTotal]
  | succ n ih => simp [pairedLeafCover, pairedLeaves, colorTotal, ih, Nat.add_comm]

/-- The paired covering is tight because all positive placements have empty ancestors. -/
theorem pairedLeafCover_tight (k n : ℕ) : TightFrom 0 (pairedLeafCover k n) := by
  have hpair : TightFrom 0 (pairedLeaves (Finset.univ : Finset (Fin k))) :=
    .fork (Or.inl rfl) (.leaf _) (.leaf _)
  induction n with
  | zero => exact hpair
  | succ n ih =>
    apply TightFrom.fork (Or.inl rfl)
    · simpa using hpair
    · simpa using ih

/-- A fair two-color tree putting one color at the first fork in each half
and the other color at the following forks. -/
def balancedEightCover : PebbledTree 2 :=
  .fork ∅
    (.fork {0} (pairedLeaves {1}) (pairedLeaves {1}))
    (.fork {1} (pairedLeaves {0}) (pairedLeaves {0}))

/-- The balanced covering has eight actual leaves. -/
theorem balancedEightCover_numLeaves : balancedEightCover.numLeaves = 8 := rfl

/-- The balanced covering uses three pebbles of each color. -/
theorem balancedEightCover_colorTotal (c : Fin 2) : balancedEightCover.colorTotal c = 3 := by
  fin_cases c <;> decide

/-- The balanced covering uses each color exactly once per path. -/
theorem balancedEightCover_path_one (c : Fin 2) :
    ∀ count ∈ balancedEightCover.pathCounts c, count = 1 := by
  fin_cases c <;> simp [balancedEightCover, pairedLeaves, pathCounts]

/-- The balanced covering is tight with aggregate ancestor totals. -/
theorem balancedEightCover_tight : TightFrom 0 balancedEightCover := by
  apply TightFrom.fork (Or.inl rfl)
  all_goals
    apply TightFrom.fork (Or.inl rfl)
    all_goals exact TightFrom.fork (Or.inr rfl) (.leaf _) (.leaf _)

end PebbledTree

end Qatlib.Foundations.TreeCoverings
