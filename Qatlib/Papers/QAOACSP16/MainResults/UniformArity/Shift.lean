/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.FullScope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The centered derivative modulo integral jumps

Twice the centered derivative has a small common offset divided by
N and an integer jump. A jump occurs only when the raw derivative
vanishes. The offset has negative mean of constant order.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPFamily Greedy

variable {V : Type} [DecidableEq V] (S : Finset V) (a b : V)

/-- At an exceptional row the integer jump cancels the sign. -/
def jump (q : Bool × (V → Bool)) (x : V → Bool) : ℤ :=
  if hole S a b q.1 q.2 x = 1 then if q.1 then -1 else 1 else 0

variable [Fintype V] (j : V) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
variable (hj : j ∉ S)
include ha hb hab hj

omit ha hb hab in
/-- A nonzero derivative has no jump at that label. -/
theorem separated (q : Bool × (V → Bool)) (x : V → Bool) :
    Greedy.slope (clause j S a b q) j x = 0 ∨ jump S a b q x = 0 := by
  by_cases h : hole S a b q.1 q.2 x = 1
  · exact Or.inl (by rw [derivative j S a b hj,h];ring)
  exact Or.inr (by simp [jump,h])

/-- Exact decomposition of the centered observation. -/
theorem shift_eq {h : ℕ} (hs : S.card = h) (q : Bool × (V → Bool)) (x : V → Bool) :
    2*MeanRule.deviation (clause j S a b q) j x =
      (jump S a b q x : ℝ) + shift q.1 / size h := by
  rw [MeanRule.deviation,derivative j S a b hj,mean j S a b hj hs,jump]
  rcases binary S a b ha hb hab q.1 q.2 x with ht|ht <;>
    rw [ht] <;> cases q.1 <;> norm_num [shift,count] <;> ring

end Qatlib.Papers.QAOACSP16.MainResults.Holes
