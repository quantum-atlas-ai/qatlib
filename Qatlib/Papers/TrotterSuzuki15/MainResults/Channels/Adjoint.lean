/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Stack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Skew-adjointness of the fixed ambient group generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- Full skew-adjointness, formulated by the negative adjoint
graph with dense domain in the fixed physical Hilbert space. -/
def SkewAdjoint (G : ℝ → Gate Space) :=
  Dense {z | ∃ v, Moves G z v} ∧
  ∀ z v, Moves G z v ↔ ∀ x y, Moves G x y → inner ℂ y z + inner ℂ x v = 0

/-- Pairings are skew on all generator-domain inputs for
the actual ambient group. -/
theorem skew_pair (h : Presents X G) (hv : Moves G z v) (hu : Moves G w u) :
    inner ℂ u z + inner ℂ w v = 0 := by
  unfold Moves at hv hu
  have he := hu.inner ℂ hv
  simp only [h.2.1,LinearIsometryEquiv.inner_map_map] at he
  rw [add_comm]
  exact he.unique (hasDerivAt_const _ _)

/-- Testing the adjoint identity on one channel at a time
recovers the full strong derivative of the direct sum. -/
theorem skew_adjoint (h : ∀ n, Realizes (A n) (U n)) :
    SkewAdjoint (action U) := by
  have hg := presents h
  constructor
  · refine (show Dense (Set.range embed) from dense).mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hg.2.2.2 x⟩
  intro z v
  refine ⟨fun hv _ _ hu => skew_pair hg hv hu,fun he => (moves_iff h).mpr ?_⟩
  intro n
  apply ((Wall.adjoint (pos n) (h n)).2 (z n) (v n)).mpr
  intro x y hx
  have ha := he _ _ (moves_one (U := U) hx)
  rwa [channel_inner,channel_inner] at ha

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
