/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairE
public import Qatlib.Papers.WongMultimark16.Search.Physical.ColorTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical input and intermediate colors in Figure 4e

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


namespace Chain

/-- The large and intermediate colors are exactly the physical classes
used in the displayed transfer. -/
theorem entry (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    TableOne 2 1 2 (pair e) (classes (paint (special e) table) {12})
      (classes (paint (special e) table) {1,7}) := by
  have h := realize e hm
  rw [← positions e]
  refine h.entry hm (by decide) (by decide) {0,1} _ _ ?_ ?_ ?_ ?_ ?_
  · norm_num [data]
  · intro t
    fin_cases t <;> simp [data,Diagram.line]
  · simp [data,Diagram.size]
    omega
  · simp [data,Diagram.size,two_mul]
  · simp [data]

/-- Physical color event on the numbered representative. -/
def event (C : Finset (Fin 13)) (m : ℕ) : Finset (Vertex m) :=
  if hm : 4 ≤ m then classes (paint (special (listed (n := 3) (by omega))) table) C else ∅

/-- Both transfers, including initiation in the named bulk class, at the
two rates and times from the table. -/
theorem arrows :
    Transfers 2 1 family (event {12}) (event {1,7})
      (fun m => firstCenter 1/m) (fun m => 1/m) := by
  apply at_table (q := 2)
  filter_upwards [eventually_ge_atTop 4] with m hm
  simp only [family,event,dite_eq_left hm]
  exact entry _ hm

end Chain

end Qatlib.Papers.WongMultimark16.Search.Physical
