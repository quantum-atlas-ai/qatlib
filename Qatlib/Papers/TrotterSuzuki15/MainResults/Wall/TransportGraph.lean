/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.WeakGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full invariant domain of each actual generator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- The full-domain graph criterion for skew-adjointness.
The generator is densely defined and its adjoint graph is
the graph of its negative. -/
def SkewAdjointGraph (U : ℝ → Gate Ambient) :=
  Dense {z | ∃ v, Velocity U z v} ∧
  ∀ z v, Velocity U z v ↔ ∀ x y, Velocity U x y →
    inner ℂ y z + inner ℂ x v = 0

/-- Translating a domain derivative to an arbitrary time on
the same orbit transports the derivative vector. -/
theorem velocity_at (h : Realizes A U) (hu : Velocity U x₁ y₁) (s : ℝ) :
    HasDerivAt (fun t => U t x₁) (U s y₁) s := by
  let L := (U s).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt _ hu
  change HasDerivAt (fun t => U s (U t x₁)) (U s y₁) 0 at hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [← h.2.2.1,zero_add,add_zero] using hd

/-- The full generator domain of a group is invariant under
that group. No common-domain invariance is inferred. -/
theorem velocity_move (h : Realizes A U) (hu : Velocity U x₁ y₁) (s : ℝ) :
    Velocity U (U s x₁) (U s y₁) := by
  let L := (U s).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt _ hu
  change HasDerivAt (fun t => U s (U t x₁)) (U s y₁) 0 at hd
  unfold Velocity
  simpa only [← h.2.2.1,add_comm s] using hd

/-- Reversing time transfers an ambient unitary from one slot
of the complex pairing to the other. -/
theorem inner_back (h : Realizes A U) (x z : Ambient) (t : ℝ) :
    inner ℂ x (U t z) = inner ℂ (U (-t) x) z := by
  rw [← (U (-t)).inner_map_map x (U t z),← h.2.2.1,neg_add_cancel,h.2.1]

/-- A vector in the negative adjoint graph differentiates
all matrix coefficients with generator-domain test vectors. -/
theorem adjoint_motion (h : Realizes A U)
    (hz : ∀ x y, Velocity U x y → inner ℂ y z + inner ℂ x v₁ = 0)
    (hu : Velocity U x₁ y₁) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ x₁ (U s z)) (inner ℂ x₁ (U t v₁)) t := by
  have hd := (velocity_at h hu (-t)).scomp t (hasDerivAt_id' t).neg
  have he := hd.inner ℂ (hasDerivAt_const t z)
  rw [inner_zero_right,zero_add,neg_smul,one_smul,inner_neg_left,
    eq_neg_of_add_eq_zero_left (hz _ _ (velocity_move h hu (-t))),neg_neg] at he
  simpa only [inner_back h] using! he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
