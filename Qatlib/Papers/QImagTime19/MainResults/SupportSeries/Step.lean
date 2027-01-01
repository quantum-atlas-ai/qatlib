/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSeries.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One normalized deletion step in weighted support mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSeries

open Finset

variable {J : Type} [DecidableEq J] {S T : Finset J} {i : J}
  {f g : Finset J → ℂ}
variable [Fintype J]
variable {x y z u : Finset J → ℂ} {c b : ℝ}

theorem estimate (i : J)
    (he : x * (1 + term {i} 1 * u) = y + term {i} 1 * z) :
    mass x ≤ mass y + 2 * mass z + mass x * (2 * mass u) := by
  rw [mul_add,mul_one] at he
  have h : x = y + term {i} 1 * z + -(x * (term {i} 1 * u)) := by
    rw [←he,add_neg_cancel_right]
  calc
    _ = _ := congrArg mass h
    _ ≤ _ := triangle _ _
    _ ≤ _ := by
      rw [negate]
      exact add_le_add ((triangle _ _).trans (add_le_add_right (enabled_bound i z) _))
        ((product _ _).trans (mul_le_mul_of_nonneg_left (enabled_bound i u) (nonneg x)))

/-- At the same perturbation threshold as spatial deletion, a factor
two per distinct label can be absorbed by the capacity increment. -/
theorem step (hp : 0 ≤ b) (hs : b ≤ 1/32) (hc : 0 ≤ c) (i : J)
    (he : x * (1 + term {i} 1 * u) = y + term {i} 1 * z)
    (hu : mass u ≤ 2*b) (hy : mass y ≤ c) (hz : mass z ≤ 2*b*c) :
    mass x ≤ c*(1+16*b) := by
  have h : 1+4*b ≤ (1+16*b)*(1-4*b) := by
    nlinarith only [hp,mul_le_mul_of_nonneg_left hs hp]
  apply le_of_mul_le_mul_right _ (by linarith only [hs] : 0 < 1-4*b)
  rw [mul_assoc c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
  linarith only [estimate i he,hy,hz,mul_le_mul_of_nonneg_left hu (nonneg x)]

end Qatlib.Papers.QImagTime19.MainResults.SupportSeries
