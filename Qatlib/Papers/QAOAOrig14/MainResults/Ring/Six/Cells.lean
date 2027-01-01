/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Five classes of strings for the six-site auxiliary ring

A configuration satisfies one, three or five of the six signed
clauses. For score three the satisfied edges contain zero, one
or two consecutive pairs. This gives five classes. The counts
below are checked against all 64 strings and all single-site flips.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- Boolean labels of the auxiliary six-site circuit. -/
abbrev Bits := Fin 6 → Bool

/-- An integer indicator including the reversed closing edge. -/
def win (x : Bits) (i : Fin 6) : ℕ :=
  if (x i = x (i+1) ↔ i = Fin.last 5) then 1 else 0

/-- Number of satisfied signed clauses. -/
def score (x : Bits) := ∑ i, win x i

/-- Classify a string by score and by adjacent satisfied pairs. -/
def cell (x : Bits) : Fin 5 :=
  if score x = 1 then 0 else if score x = 5 then 3 else
    let a := ∑ i, win x i * win x (i+1)
    if a = 2 then 1 else if a = 1 then 2 else 4

/-- The score attached to each class, in the chosen order. -/
def value : Fin 5 → ℕ := ![1,3,3,5,3]

/-- Row i counts the neighbors of a single class-i string, grouped
by the class of the flipped string. Each row sums to six. -/
def count : Fin 5 → Fin 5 → ℕ :=
  ![![2,2,2,0,0],![2,0,2,2,0],![1,1,2,1,1],![0,2,2,2,0],![0,0,6,0,0]]

private theorem all_bits (P : Bits → Prop)
    (h : ∀ a b c d e f : Bool, P ![a,b,c,d,e,f]) (x : Bits) : P x := by
  have he : (![x 0,x 1,x 2,x 3,x 4,x 5] : Bits) = x := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Every Boolean label has the score assigned by its class. -/
theorem score_cell (x : Bits) : score x = value (cell x) := by
  refine all_bits (fun z => score z = value (cell z)) ?_ x
  decide +kernel

/-- Exact integer counts for all single-site transitions. -/
theorem cell_neighbors (x : Bits) :
    ∀ j : Fin 5, (∑ i, if cell (toggle i x) = j then 1 else 0) = count (cell x) j := by
  refine all_bits (fun z => ∀ j : Fin 5,
    (∑ i, if cell (toggle i z) = j then 1 else 0) = count (cell z) j) ?_ x
  decide +kernel

/-- The integer labels reproduce the actual real cost operator. -/
theorem cost_cell (x : Bits) : Signed.cost (Fin.last 5) x = (value (cell x) : ℝ) := by
  rw [← score_cell,score,Nat.cast_sum,Signed.cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Signed.reward_eq,win]
  split <;> simp

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
