/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of graph norms without invariance of the pulse groups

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

/-- On this particular arc the observable and commutator are bounded
in the graph norm of the total generator. -/
structure Bounds (X Y : Operator D) (z : ℝ → D) (x y M C : ℝ) : Prop where
  /-- Bound on the observable. -/
  val : ∀ s ∈ uIcc x y, ‖Y (z s)‖ ≤ M
  /-- Bound on the total generator after the observable. -/
  gen : ∀ s ∈ uIcc x y, ‖X (Y (z s))‖ ≤ M
  /-- Bound on the commutator. -/
  bracket : ∀ s ∈ uIcc x y, ‖ad X Y (z s)‖ ≤ C
  /-- Bound on the total generator after the commutator. -/
  higher : ∀ s ∈ uIcc x y, ‖X (ad X Y (z s))‖ ≤ C

/-- Transporting the observable backwards removes the total
generator, leaving a norm bound in terms of the commutator. -/
theorem Bounds.value (b : Bounds X Y z x y M C) (hU : Generated X U)
    (hz : Along U v z (uIcc x y)) (hy : Testable Y) :
    ‖Y (z y)‖ ≤ ‖Y (z x)‖ + C * dist x y := by
  have hm := (norm_nonneg _).trans (b.val x left_mem_uIcc)
  have hc := (norm_nonneg _).trans (b.bracket x left_mem_uIcc)
  let F := fun s => U (-s) (Y (z s))
  let G := fun s => U (-s) (ad X Y (z s))
  have hh : ‖F y‖ ≤ ‖F x‖ + C * dist x y := by
    refine compare (G := G) hc (fun w t ht => ?_) (fun t ht => ?_)
    · have hd := translated hU hz hy hm hc b.val b.gen b.bracket w 0 ht
      simpa only [bring_back hU, neg_zero, hU.zero, F, G] using! hd
    · simpa only [G, LinearIsometryEquiv.norm_map, Completion.norm_coe] using b.bracket t ht
  simpa only [F, LinearIsometryEquiv.norm_map, Completion.norm_coe] using hh

/-- Testing against a translate and subtracting the original test
gives a commutator estimate with an extra small factor |h|. -/
theorem Bounds.displacement (b : Bounds X Y z x y M C) (hU : Generated X U)
    (hz : Along U v z (uIcc x y)) (hy : Testable Y) (h : ℝ) :
    ‖U h (Y (z y)) - (Y (z y) : Completion D)‖ ≤
      ‖U h (Y (z x)) - (Y (z x) : Completion D)‖ + |h| * C * dist x y := by
  have hm := (norm_nonneg _).trans (b.val x left_mem_uIcc)
  have hc := (norm_nonneg _).trans (b.bracket x left_mem_uIcc)
  let F := fun s => U (-s) (U h (Y (z s)) - (Y (z s) : Completion D))
  let G := fun s => U (-s) (U h (ad X Y (z s)) - (ad X Y (z s) : Completion D))
  have hh : ‖F y‖ ≤ ‖F x‖ + |h| * C * dist x y := by
    refine compare (G := G) (by positivity) (fun w t ht => ?_) (fun t ht => ?_)
    · have hd := fun a => translated hU hz hy hm hc b.val b.gen b.bracket w a ht
      have he := (hd (-h)).sub (hd 0)
      simpa only [bring_back hU,neg_neg,neg_zero,hU.zero,F,G,map_sub,inner_sub_right,neg_sub_neg,
        neg_sub] using! he
    · dsimp only [G]
      rw [LinearIsometryEquiv.norm_map]
      exact (speed hU _ h).trans (mul_le_mul_of_nonneg_left (b.higher t ht) (abs_nonneg h))
  simpa only [F,LinearIsometryEquiv.norm_map] using hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
