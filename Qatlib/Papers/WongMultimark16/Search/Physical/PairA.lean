/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SameClique
public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Figure 4a with k marks in any chosen clique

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

variable {P : Finset (Label m)}

/-- The actual marked set with a specified home and set of destinations. -/
def marks (i : Label m) (P : Finset (Label m)) :=
  Finset.univ.filter (fun v : Vertex m => v.1 = i ∧ v.2.val ∈ P)

/-- The diagram selects exactly the marked arcs of the given row. -/
theorem positions (hi : i ∉ P) (k : ℕ) :
    (data m k).marks (paint (distinction i P) table) = marks i P := by
  have he : ∀ a b, table a b ∈ (data m k).red ↔ (a = 0 ∧ b = 1) := by
    simp only [data]
    decide
  ext1 v
  rw [Diagram.accepted,paint,he,marks,Finset.mem_filter,destination hi]
  by_cases h : v.1 = i <;> by_cases hj : v.1 ∈ P <;> simp [distinction,h,hj]

/-- The reduction applies to the specified physical marks, for any number
of real-valued rate changes. -/
theorem dynamics (hi : i ∉ P) (hp : P.card = k) (hk : 2 ≤ k) (hm : k+2 ≤ m)
    (L : List Pulse) :
    Module.finrank ℂ ((data m k).space (paint (distinction i P) table)) = 8 ∧
    chance (marks i P) (run (generator (marks i P)) L (start m)) =
      chance (data m k).red (run (data m k).reduced L ((data m k).input m)) := by
  have hr := realize hi hp hk hm
  rw [← positions hi k]
  exact ⟨hr.dimension,hr.probability L⟩

/-- The sole active clique contains all k marked vertices. -/
theorem layout (hi : i ∉ P) (hp : P.card = k) (hk : 2 ≤ k) (hm : k+2 ≤ m) :
    ∃ R, R.card = 1 ∧ Layout R (marks i P) k := by
  have hr := realize hi hp hk hm
  rw [← positions hi k]
  refine ⟨activeRows (grouping ∘ distinction i P) {0},?_,hr.layout ?_⟩
  · rw [hr.rows_count]
    simp [data]
  · intro t
    fin_cases t <;> simp [Diagram.line,data]

/-- Pick destinations by the numbering of the labels above zero. -/
def targets (m k : ℕ) := (Finset.univ : Finset (Label m)).filter
  (fun i => i.val ≠ 0 ∧ i.val ≤ k)

/-- The first k positive labels, when they exist, give k distinct targets. -/
theorem target_count (h : k ≤ m) : (targets m k).card = k := by
  let e : Fin k ↪ Label m :=
    ⟨fun j => ⟨j.val+1,by omega⟩,fun a b he => by
      apply Fin.ext
      have ht := congrArg Fin.val he
      exact Nat.add_right_cancel ht⟩
  have he : targets m k = Finset.univ.map e := by
    ext j
    simp only [targets,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨hj,hk⟩
      exact ⟨⟨j.val-1,by omega⟩,Fin.ext (show j.val-1+1=j.val by omega)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨Nat.succ_ne_zero _,x.isLt⟩
  simp [he]

/-- Numbered family of fixed-k same-clique layouts. -/
def family (k m : ℕ) := marks (0 : Label m) (targets m k)

/-- Eventual physical realization including the case k = 2. -/
theorem arranged (hk : 2 ≤ k) : Arranged 1 k (family k) := by
  filter_upwards [eventually_ge_atTop (k+2)] with m hm
  exact layout (by simp [targets]) (target_count (by omega)) hk hm

/-- The exact two-stage walk succeeds for fixed k. -/
theorem success (hk : 2 ≤ k) :
    Tendsto (fun m => chance (family k m) (twoPulses (family k m) 1 k
      (((k:ℝ)+1)/m) (1/m))) atTop (𝓝 1) :=
  (arranged hk).table (by decide) (by omega)

end SameClique

end Qatlib.Papers.WongMultimark16.Search.Physical
