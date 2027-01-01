/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinSearch
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.CyclicSymmetry
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.ThreeCurves
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rigid and symmetric graphs with the same three search curves

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Latin

/-- A cyclic square with the same order as the rigid example. -/
def companion (t : ℕ) := board (cyclic (side t-2))

/-- The two graphs have identical strongly regular parameters. -/
theorem companion_srg (t : ℕ) :
    (graph (companion t)).IsSRGWith ((side t)^2) (3*(side t-1)) (side t) 6 := by
  have he : Fintype.card (Fin (side t-2+2)) = side t := by
    rw [Fintype.card_fin,Nat.sub_add_cancel (le_trans (by decide) (large_side t))]
  have h := parameters (companion t) (by rw [he]; exact le_trans (by decide) (large_side t))
  rw [he] at h
  exact h

/-- Exact finite equality of all three measured curves for two graphs
of opposite symmetry types. The mark, rate and time are arbitrary. -/
theorem same_curves (t : ℕ) (w : Cell (exampleBoard t)) (v : Cell (companion t)) (γ τ : ℝ) :
    Rigid (exampleBoard t) ∧ ¬Rigid (companion t) ∧
    Cells.measuredMass (graph (exampleBoard t)) w γ τ =
    Cells.measuredMass (graph (companion t)) v γ τ := by
  refine ⟨example_rigid t,cyclic_not_rigid _,?_⟩
  rw [Cells.measure (example_srg t),Cells.measure (companion_srg t)]

/-- In particular the marked success probability on the rigid graph
equals that on the cyclic graph for every finite member. -/
theorem same_success (t : ℕ) (w : Cell (exampleBoard t)) (v : Cell (companion t)) (γ τ : ℝ) :
    success (graph (exampleBoard t)) w γ τ = success (graph (companion t)) v γ τ :=
  congrFun (same_curves t w v γ τ).2.2 0

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
