/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm estimates from transported pairings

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

/-- A dense set of weak tests suffices to compare norms at the two
ends of the arc. -/
theorem compare {F G : ℝ → Completion D} (hc : 0 ≤ C)
    (hd : ∀ w : D, ∀ t ∈ uIcc x y, HasDerivWithinAt
      (fun s => ⟪(w : Completion D), F s⟫) (-⟪(w : Completion D), G t⟫) (uIcc x y) t)
    (hb : ∀ t ∈ uIcc x y, ‖G t‖ ≤ C) :
    ‖F y‖ ≤ ‖F x‖ + C * dist x y := by
  have hx : ‖F y - F x‖ ≤ C * dist x y := by
    apply (weak_iff _ (by positivity)).mpr
    intro w
    induction w using Completion.induction_on with
    | hp =>
      have hl : Continuous (fun z : Completion D => ⟪z, F y - F x⟫) :=
        continuous_id.inner continuous_const
      exact isClosed_le hl.norm (continuous_id.norm.mul continuous_const)
    | ih v =>
      rw [inner_sub_right, ← mul_assoc]
      refine scalar_arc (hd v) (fun t ht => ?_)
      rw [norm_neg]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hb t ht) (norm_nonneg _))
  linarith only [hx, norm_sub_norm_le (F y) (F x)]

/-- The displacement along a physical group is bounded by elapsed
time times the generator norm at the starting vector. -/
theorem speed (hU : Generated X U) (v : D) (h : ℝ) :
    ‖U h v - (v : Completion D)‖ ≤ |h| * ‖X v‖ := by
  have he : ‖U h v - U 0 (v : Completion D)‖ ≤ ‖X v‖ * dist (0:ℝ) h := by
    apply weak_arc (z := fun s => U s (v : Completion D)) (norm_nonneg (X v))
    intro w
    refine ⟨fun s => ⟪w, U s (X v)⟫, fun s _ => ?_, fun s _ => ?_⟩
    · have hh := (hasDerivAt_const s w).inner ℂ (velocity hU v s)
      rw [inner_zero_left,add_zero] at hh
      exact hh.hasDerivWithinAt
    · simpa only [LinearIsometryEquiv.norm_map, Completion.norm_coe]
        using norm_inner_le_norm w (U s (X v))
  rwa [hU.zero,dist_zero_left,Real.norm_eq_abs,mul_comm] at he

/-- A single translated pairing can be read on the inverse orbit. -/
theorem bring_back (hU : Generated X U) (t h : ℝ) (w v : D) :
    ⟪U (h+t) w, (v : Completion D)⟫ =
      ⟪(w : Completion D), U (-t) (U (-h) v)⟫ := by
  rw [← (U (h+t)).inner_map_map (w : Completion D), ← hU.add, ← hU.add,
    show h+t + -t + -h = 0 by ring, hU.zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
