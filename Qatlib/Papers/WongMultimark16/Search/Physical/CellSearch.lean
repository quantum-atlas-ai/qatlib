/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CellMatrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact restriction of any rate sequence to normalized colors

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


/-- Physical membership in the marked set is read off the color. -/
theorem Diagram.accepted (D : Diagram s d) (f : Vertex m → Fin d) (v : Vertex m) :
    v ∈ D.marks f ↔ f v ∈ D.red := by simp [Diagram.marks,classes]

/-- The marked projection acts on every accepted color. -/
theorem Diagram.project (D : Diagram s d) (f : Vertex m → Fin d)
    (x : EuclideanSpace ℂ (Fin d)) :
    op (oracle (D.marks f)) (D.embed f x) = D.embed f (op (oracle D.red) x) := by
  ext1 v
  simp only [oracle_at,Diagram.embed_at,Diagram.accepted,mul_ite,mul_zero]

/-- The exact reduced Hamiltonian in every case of Tables 1 and 2. -/
theorem Realized.search (h : Realized D r f) (γ : ℝ) (x : EuclideanSpace ℂ (Fin d)) :
    op (generator (D.marks f) γ) (D.embed f x) = D.embed f (op (D.reduced γ) x) :=
  sector (-(γ:ℂ)) h.adjacency (D.project f) x

/-- Physical marked probability equals the sum on the reduced marked colors. -/
theorem Realized.measured (h : Realized D r f) (x : EuclideanSpace ℂ (Fin d)) :
    chance (D.marks f) (D.embed f x) = chance D.red x := by
  rw [chance_eq,chance_eq,Diagram.project,h.isometry]

/-- Exact normalized initial color coordinates. -/
def Diagram.input (D : Diagram s d) (m : ℕ) :=
  groupedInput D.mass (ρ (m*(m+1)))

/-- The initial state belongs to the displayed subspace. -/
theorem Realized.input (h : Realized D r f) : D.embed f (D.input m) = start m :=
  initial f h.positive start_at

/-- Arbitrary chronological lists of real-rate evolutions are represented exactly. -/
theorem Realized.sequence (h : Realized D r f) (L : List Pulse) :
    run (generator (D.marks f)) L (start m) = D.embed f (run D.reduced L (D.input m)) := by
  rw [← h.input]
  exact restricted_run h.search L _

/-- Exact equivalence for the reported success event. -/
theorem Realized.probability (h : Realized D r f) (L : List Pulse) :
    chance (D.marks f) (run (generator (D.marks f)) L (start m)) =
      chance D.red (run D.reduced L (D.input m)) := by
  rw [h.sequence,h.measured]

/-- A complete reduction certificate for the given ordering of the colors. -/
def Reduction (D : Diagram s d) (f : Vertex m → Fin d) :=
  Module.finrank ℂ (D.space f) = d ∧
  (∀ x, ‖D.embed f x‖ = ‖x‖) ∧
  (∀ γ x, op (generator (D.marks f) γ) (D.embed f x) = D.embed f (op (D.reduced γ) x)) ∧
  (∀ L, run (generator (D.marks f)) L (start m) = D.embed f (run D.reduced L (D.input m))) ∧
  (∀ L, chance (D.marks f) (run (generator (D.marks f)) L (start m)) =
    chance D.red (run D.reduced L (D.input m)))

/-- From the audited integer counts to the exact search subspace. -/
theorem Realized.reduction (h : Realized D r f) : Reduction D f :=
  ⟨h.dimension,h.isometry,h.search,h.sequence,h.probability⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
