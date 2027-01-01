/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CellSearch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deriving uniform-per-row hypotheses directly from the diagram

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
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- The union of a chosen family of clique types. -/
def activeRows (r : Label m → Fin s) (S : Finset (Fin s)) :=
  Finset.univ.filter (fun i => r i ∈ S)

/-- Number of active complete graphs. -/
theorem Realized.rows_count (h : Realized D r f) (S : Finset (Fin s)) :
    (activeRows r S).card = ∑ j ∈ S, D.height j := h.1.union S

/-- Multiplicity of an event represented by several colors. -/
theorem Realized.event_size (h : Realized D r f) (C : Finset (Fin d)) :
    (classes f C).card = ∑ j ∈ C, D.size j := h.counts.union C

/-- Restricting a union of colors to one physical clique. -/
theorem Realized.row_count (h : Realized D r f) (C : Finset (Fin d)) (i : Label m) :
    (Finset.univ.filter (fun j : Arm i => (⟨i,j⟩ : Vertex m) ∈ classes f C)).card =
      ∑ j ∈ C, D.line (r i) j := by
  simpa [classes] using (h.2.1 i).union C

/-- Counting the accepted colors per type is sufficient for the dynamical
hypothesis, even when a marked color has several vertices. -/
theorem Realized.layout (h : Realized D r f) {S : Finset (Fin s)}
    (hc : ∀ t, ∑ j ∈ D.red, D.line t j = if t ∈ S then k else 0) :
    Layout (activeRows r S) (D.marks f) k := by
  intro i
  rw [Diagram.marks,h.row_count,hc]
  simp [activeRows]

/-- Criterion for an intermediate class to be contained in the active rows. -/
theorem Realized.subset (h : Realized D r f) {S : Finset (Fin s)} {C : Finset (Fin d)}
    (hc : ∀ c ∈ C, D.owner c ∈ S) : classes f C ⊆ rows (activeRows r S) := by
  intro v hv
  rw [in_rows,activeRows,Finset.mem_filter,h.2.2.1]
  exact ⟨Finset.mem_univ _,hc _ (Finset.mem_filter.mp hv).2⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
