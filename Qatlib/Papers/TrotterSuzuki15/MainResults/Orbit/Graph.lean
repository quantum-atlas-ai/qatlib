/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Variation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A propagation inequality for the full graph seminorm

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A finite difference estimate controls the graph component
without requiring a derivative of a higher raw product. -/
theorem Bounds.graph (b : Bounds X Y z x y M C) (hU : Generated X U)
    (hz : Along U v z (uIcc x y)) (hy : Testable Y) :
    ‖X (Y (z y))‖ ≤ ‖X (Y (z x))‖ + C * dist x y :=
  pass_limit hU _ _ (b.displacement hU hz hy)

/-- Height of the finite family together with one total derivative. -/
def gauge (X : Operator D) (H : J → Operator D) (v : D) : ℝ :=
  max ‖fun i => H i v‖ ‖fun i => X (H i v)‖

/-- The joint height is nonnegative even for an empty family. -/
theorem nonneg (X : Operator D) (H : J → Operator D) (v : D) :
    0 ≤ gauge X H v := (norm_nonneg _).trans (le_max_left _ _)

/-- Characterization in terms of individual generator norms. -/
theorem gauge_le (hm : 0 ≤ M) :
    gauge X H v ≤ M ↔ (∀ i, ‖H i v‖ ≤ M) ∧ (∀ i, ‖X (H i v)‖ ≤ M) := by
  rw [gauge,max_le_iff,pi_norm_le_iff_of_nonneg hm,pi_norm_le_iff_of_nonneg hm]

/-- A continuous time parametrization gives closed sublevels of the
joint height, without assuming its continuity. -/
theorem gauge_closed {S : Set ℝ} (hU : Generated X U) (hz : Along U v z S)
    (hh : ∀ i, Testable (H i)) {u : ℝ → ℝ} (hu : Continuous u)
    (hs : ∀ t, u t ∈ S) (n : ℕ) : IsClosed {t | gauge X H (z (u t)) ≤ n} := by
  have he : {t | gauge X H (z (u t)) ≤ n} =
      (⋂ i, {t | ‖H i (z (u t))‖ ≤ (n:ℝ)}) ∩
        (⋂ i, {t | ‖X (H i (z (u t)))‖ ≤ (n:ℝ)}) := by
    ext s
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,gauge_le (Nat.cast_nonneg n)]
  rw [he]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => (hh i).closed hU hz hu hs (Nat.cast_nonneg n)
  exact isClosed_iInter fun i =>
    ((testable_skew (skew hU)).mul (hh i)).closed hU hz hu hs (Nat.cast_nonneg n)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
