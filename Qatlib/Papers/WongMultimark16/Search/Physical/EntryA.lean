/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PairA
public import Qatlib.Papers.WongMultimark16.Search.Physical.ColorTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical input and intermediate colors in Figure 4a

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


namespace SameClique

/-- The large and intermediate colors are exactly the physical classes
used in the displayed transfer. -/
theorem entry {P : Finset (Label m)} (hi : i ∉ P) (hc : P.card = k)
    (hk : 2 ≤ k) (hm : k+2 ≤ m) :
    TableOne 1 k k (marks i P) (classes (paint (distinction i P) table) {6})
      (classes (paint (distinction i P) table) {1}) := by
  have h := realize hi hc hk hm
  rw [← positions hi k]
  refine h.entry hm (by decide) (by omega) {0} _ _ ?_ ?_ ?_ ?_ ?_
  · norm_num [data]
  · intro t
    fin_cases t <;> simp [data,Diagram.line]
  · simp [data,Diagram.size]
  · simp [data,Diagram.size]
  · simp [data]

/-- Physical color event on the numbered representative. -/
def event (k : ℕ) (C : Finset (Fin 8)) (m : ℕ) : Finset (Vertex m) :=
  classes (paint (distinction (0:Label m) (targets m k)) table) C

/-- Both transfers, including initiation in the named bulk class, at the
two rates and times from the table. -/
theorem arrows (hk : 2 ≤ k) :
    Transfers 1 k (family k) (event k {6}) (event k {1})
      (fun m => firstCenter k/m) (fun m => 1/m) := by
  apply at_table (q := k)
  filter_upwards [eventually_ge_atTop (k+2)] with m hm
  exact entry (by simp [targets]) (target_count (by omega)) hk hm

end SameClique

end Qatlib.Papers.WongMultimark16.Search.Physical
