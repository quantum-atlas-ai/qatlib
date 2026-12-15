/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Grind

/-!
# Alternating orbits of a two-mode action

A step sends a strain mode to a velocity mode with an advanced coefficient, and sends a velocity
mode back without changing the coefficient. Starting from the strain mode yields explicit formulas
for both parities without assuming a decomposition of the full state space.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Qatlib.Foundations.DiscreteSteps.Alternation

/-- Recursively apply one generator step per moment. -/
def moment {W : Type} (step : W → W) (w : W) : Nat → W
  | 0 => w
  | n+1 => step (moment step w n)

/-- The standing-wave moment reduction holds for any scalar algebra and any
velocity and strain embeddings. The assumptions specify just the two physical
generator actions; the exterior state need not split into a two-dimensional space. -/
theorem matchedModeMoments {W R : Type}
    (step : W → W) (vel strain : R → W) (advance : R → R)
    (c : Nat → R) (hc : ∀ n, c (n+1) = advance (c n))
    (hs : ∀ r, step (strain r) = vel (advance r))
    (hv : ∀ r, step (vel r) = strain r) (n : Nat) :
    moment step (strain (c 0)) (2*n) = strain (c n) ∧
      moment step (strain (c 0)) (2*n+1) = vel (c (n+1)) := by
  induction n with
  | zero =>
    constructor
    · rfl
    · rw [moment, moment, hs, hc]
  | succ n ih =>
    have hi : 2*(n+1) = 2*n+1+1 := by omega
    have hEven : moment step (strain (c 0)) (2*(n+1)) = strain (c (n+1)) := by
      rw [hi, moment, ih.2, hv]
    refine ⟨hEven, ?_⟩
    rw [moment, hEven, hs]
    exact congrArg vel (hc (n+1)).symm

end Qatlib.Foundations.DiscreteSteps.Alternation
