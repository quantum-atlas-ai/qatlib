/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring

/-! Error bounds for inexact iterations near a fixed point. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.DiscreteSteps.AffineError

@[expose] public section

/-- A norm-proportional perturbation preserves a one-step bound around a fixed point. -/
theorem dist_approx_fixedPoint_le {E : Type} [NormedAddCommGroup E]
    (original approx : E → E) (x u : E) (θ β : ℝ) (hβ : 0 ≤ β)
    (hfix : original u = u)
    (hcontract : dist (original x) (original u) ≤ θ * dist x u)
    (hperturb : dist (approx x) (original x) ≤ β * ‖x‖) :
    dist (approx x) u ≤ (θ + β) * dist x u + β * ‖u‖ := by
  have hx : ‖x‖ ≤ dist x u + ‖u‖ := by
    simpa using dist_triangle x u 0
  calc
    dist (approx x) u ≤ dist (approx x) (original x) + dist (original x) u :=
      dist_triangle _ _ _
    _ ≤ β * (dist x u + ‖u‖) + θ * dist x u := by
      have hfixed : dist (original x) u ≤ θ * dist x u := by
        simpa only [hfix] using hcontract
      exact add_le_add (hperturb.trans (mul_le_mul_of_nonneg_left hx hβ)) hfixed
    _ = (θ + β) * dist x u + β * ‖u‖ := by ring

/-- The inexact iteration has a geometric error bound about its error floor. -/
theorem le_geometric_of_affine_step (e : ℕ → ℝ) (γ b c : ℝ) (hγ : 0 ≤ γ)
    (hstep : ∀ i : ℕ, e (i + 1) ≤ γ * e i + b) (hfloor : γ * c + b = c)
    (k : ℕ) : e k ≤ γ ^ k * (e 0 - c) + c := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      e (k + 1) ≤ γ * e k + b := hstep k
      _ ≤ γ * (γ ^ k * (e 0 - c) + c) + b :=
        add_le_add (mul_le_mul_of_nonneg_left ih hγ) le_rfl
      _ = γ ^ (k + 1) * (e 0 - c) + (γ * c + b) := by
        rw [pow_succ]
        ring
      _ = γ ^ (k + 1) * (e 0 - c) + c := by rw [hfloor]

end
end Qatlib.Foundations.DiscreteSteps.AffineError
