/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DisjointEnds
public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual marked set and the search algorithm in Figure 4d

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


namespace DisjointEnds

variable (e : Fin 4 ↪ Label m)

/-- The two marked arcs with arbitrary distinguished clique labels. -/
def pair : Finset (Vertex m) :=
  {node (e.injective.ne (show (2 : Fin 4) ≠ 0 by decide)),
   node (e.injective.ne (show (3 : Fin 4) ≠ 1 by decide))}

/-- Membership in the reduced marked colors is precisely the two
specified physical positions. -/
theorem positions : (data m).marks (paint (special e) table) = pair e := by
  have ht : ∀ a b, table a b ∈ (data m).red ↔
      (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) := by
    simp only [data]
    decide
  ext1 v
  rw [Diagram.accepted,paint,ht,pair,Finset.mem_insert,Finset.mem_singleton,same,same]
  have he0 : ∀ i, special e i = 0 ↔ i = e 0 := special_eq e 0
  have he1 : ∀ i, special e i = 1 ↔ i = e 1 := special_eq e 1
  have he2 : ∀ i, special e i = 2 ↔ i = e 2 := special_eq e 2
  have he3 : ∀ i, special e i = 3 ↔ i = e 3 := special_eq e 3
  simp only [he0,he1,he2,he3,node]

/-- Exact 11-dimensional dynamics on these marked positions, for any rate sequence. -/
theorem dynamics (hm : 5 ≤ m) (L : List Pulse) :
    Module.finrank ℂ ((data m).space (paint (special e) table)) = 11 ∧
    chance (pair e) (run (generator (pair e)) L (start m)) =
      chance (data m).red (run (data m).reduced L ((data m).input m)) := by
  rw [← positions]
  exact ⟨(realize e hm).dimension,(realize e hm).probability L⟩

/-- Each of the two active cliques has exactly one marked vertex. -/
theorem layout (hm : 5 ≤ m) : ∃ R, R.card = 2 ∧ Layout R (pair e) 1 := by
  have hr := realize e hm
  rw [← positions]
  refine ⟨activeRows (grouping ∘ special e) ({0} : Finset (Fin 3)),?_,hr.layout ?_⟩
  · rw [hr.rows_count]
    norm_num [data]
  · intro t
    fin_cases t <;> simp [Diagram.line,data]

/-- The numbered representative for every sufficiently large clique size. -/
def family (m : ℕ) : Finset (Vertex m) :=
  if hm : 5 ≤ m then pair (listed (n := 4) (by omega)) else ∅

/-- The explicit family satisfies the physical search hypotheses. -/
theorem arranged : Arranged 2 1 family := by
  filter_upwards [eventually_ge_atTop 5] with m hm
  rw [family,dite_eq_left hm]
  exact layout _ hm

/-- Success of the two original walks on the numbered family. -/
theorem success :
    Tendsto (fun m => chance (family m)
      (twoPulses (family m) 2 1 (2/m) (1/m))) atTop (𝓝 1) := by
  simpa only [show firstCenter 1 = 2 by norm_num [firstCenter]] using
    arranged.table (by decide) (by decide)

end DisjointEnds

end Qatlib.Papers.WongMultimark16.Search.Physical
