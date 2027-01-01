/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TableLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical color counts sufficient for the three limiting transfers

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


/-- Consistency of the marked, bulk, and blue cells with their physical
sizes and row assignments. -/
theorem Realized.entry (h : Realized D r f) {p q : ℕ} (hm : q+2 ≤ m)
    (hp : 0 < p) (hk : 0 < k) (S : Finset (Fin s)) (C A : Finset (Fin d))
    (ht : ∑ t ∈ S, D.height t = p)
    (hw : ∀ t, ∑ j ∈ D.red, D.line t j = if t ∈ S then k else 0)
    (hg : ∑ j ∈ C, D.size j = (m-q)*(m-q-1))
    (hb : ∑ j ∈ A, D.size j = p*(m-q))
    (ha : ∀ c ∈ A, D.owner c ∈ S) :
    TableOne p k q (D.marks f) (classes f C) (classes f A) :=
  ⟨hm,hp,hk,(h.event_size C).trans hg,(h.event_size A).trans hb,activeRows r S,
    (h.rows_count S).trans ht,h.layout hw,h.subset ha⟩

/-- A fixed number of omitted endpoint labels gives simultaneous convergence
at the exact leading rates. -/
theorem at_table {p q : ℕ} {x y z : (m : ℕ) → Finset (Vertex m)}
    (h : ∀ᶠ m in atTop, TableOne p k q (x m) (y m) (z m)) :
    Transfers p k x y z (fun m => firstCenter k/m) (fun m => 1/m) :=
  table_limit h (tuned_center _) (tuned_center _)

end Qatlib.Papers.WongMultimark16.Search.Physical
