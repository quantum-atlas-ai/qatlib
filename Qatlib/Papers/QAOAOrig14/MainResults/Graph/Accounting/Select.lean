/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Loops
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Accuracy

@[expose] public section

/-!
# Classical selection by a counted scan

Retain a running best index and its score. Charge one comparison per
challenger besides the cells in its score evaluation. The seed index
may occur again in the scan.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

variable {ι : Type} (F : ι → ℝ × ℕ) (a : ι)

/-- A recursive comparison of each candidate against the best
remaining entry, caching the winning value. -/
def select : List ι → ι × ℝ × ℕ
  | [] => (a,F a)
  | i :: rest =>
    let y := select rest
    let x := F i
    if y.2.1 ≤ x.1 then (i,x.1,y.2.2+x.2+1)
    else (y.1,y.2.1,y.2.2+x.2+1)

/-- Selection returns the actual evaluation of the winning row. -/
theorem select_value (L : List ι) : (select F a L).2.1 = (F (select F a L).1).1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [select]
    split
    · rfl
    · exact ih

/-- Each listed candidate scores at most the returned value. -/
theorem select_upper (L : List ι) (i : ι) (hi : i ∈ L) :
    (F i).1 ≤ (select F a L).2.1 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [select]
    rcases List.mem_cons.mp hi with rfl|h
    · split
      · exact le_rfl
      · next hx => exact le_of_not_ge hx
    · split
      · next hx => exact (ih h).trans hx
      · exact ih h

/-- With at most c cells per score, scanning m entries after the initial
seed costs at most (m+1)c + m cells. -/
theorem select_cost {c : ℕ} (h : ∀ i, (F i).2 ≤ c) (L : List ι) :
    (select F a L).2.2 ≤ (L.length+1)*c + L.length := by
  induction L with
  | nil => simpa [select] using h a
  | cons i L ih =>
    rw [select,List.length_cons,Nat.succ_mul]
    have hi := h i
    split <;> dsimp only <;> omega

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
