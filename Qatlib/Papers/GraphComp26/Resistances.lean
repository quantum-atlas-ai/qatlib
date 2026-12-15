/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.OpenGraph.OpenPaths
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite resistance calculations for graph composition

[Cornelissen2026GraphComposition], Definition 4.1 and Theorem 4.6.
Child acceptance selects available edges. For finite resistances the
Dirichlet flow energy uses resistance times squared current. The
two-branch calculations give exact series and parallel interfaces.
-/

@[expose] public section

namespace Qatlib.Papers.GraphComp26.Resistances

open Qatlib.Concepts.OpenGraph.OpenPaths
open scoped BigOperators

/-- A host with one Boolean child function per edge computes open-edge
connectivity on the common input. -/
def GraphAccepts {D V E : Type} (network : EdgeNetwork V E) (child : E → D → Bool)
    (source sink : V) (input : D) : Prop :=
  OpenConnected network (fun e => child e input = true) source sink

/-- Replacing a child by an equivalent local program preserves the graph
connectivity function under the same host wiring. -/
theorem graph_accepts_congr {D V E : Type} (network : EdgeNetwork V E)
    (child replacement : E → D → Bool) (agrees : ∀ e x, child e x = replacement e x)
    (source sink : V) (input : D) :
    GraphAccepts network child source sink input ↔
      GraphAccepts network replacement source sink input := by
  have same : (fun e => child e input = true) = (fun e => replacement e input = true) := by
    funext e
    rw [agrees e input]
  unfold GraphAccepts
  rw [same]

/-- Energy in the finite-resistance part of the electrical model,
specialized to real currents. -/
noncomputable def flowEnergy {E : Type} [Fintype E] (resistance current : E → ℝ) : ℝ :=
  ∑ e, resistance e * current e ^ 2

/-- The unit current in a two-edge series network has energy equal to
the sum of the resistances. -/
theorem series_energy {r s first second : ℝ} (unit : first = 1)
    (conserved : first = second) :
    r * first ^ 2 + s * second ^ 2 = r + s := by
  rw [← conserved, unit]
  simp

/-- The feasible energy for parallel branches splits unit current into
`current` and `1 - current`. -/
noncomputable def parallelEnergy (r s current : ℝ) : ℝ :=
  r * current ^ 2 + s * (1 - current) ^ 2

/-- The exact energy identity identifies the minimizer of the
two-branch parallel resistance. -/
theorem parallel_energy_decomposition {r s : ℝ} (positive : 0 < r + s) (current : ℝ) :
    parallelEnergy r s current =
      r * s / (r + s) + (r + s) * (current - s / (r + s)) ^ 2 := by
  unfold parallelEnergy
  field_simp [ne_of_gt positive]
  ring

/-- The parallel-network resistance is attained by the weighted current
split and bounds every other unit split below. -/
theorem parallel_effective_resistance {r s : ℝ} (positive : 0 < r + s) :
    parallelEnergy r s (s / (r + s)) = r * s / (r + s) ∧
      ∀ current, r * s / (r + s) ≤ parallelEnergy r s current := by
  constructor
  · simp [parallel_energy_decomposition positive]
  · intro current
    rw [parallel_energy_decomposition positive]
    exact le_add_of_nonneg_right (mul_nonneg positive.le (sq_nonneg _))

end Qatlib.Papers.GraphComp26.Resistances
