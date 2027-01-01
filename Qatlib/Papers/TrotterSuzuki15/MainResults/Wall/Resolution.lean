/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Failure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scale family with fixed and vanishing tolerance cases
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
variable {s y : ℝ}

/-- Choose a wall spacing in phase equal to s⁻⁴. This makes
both the lower and upper scales polynomial in s. -/
def spacing (s : ℝ) := 1/s^4

/-- The scale parameter produces a valid wall spacing. -/
theorem valid (hs : 1 ≤ s) : 0 < spacing s ∧ spacing s ≤ 1 := by
  have hp := zero_lt_one.trans_le hs
  unfold spacing
  exact ⟨by positivity,(div_le_one₀ (by positivity)).mpr (one_le_pow₀ hs)⟩

/-- A single family covers a fixed positive tolerance and
positive tolerances tending to zero. -/
def Accuracy (s ε : ℝ) := 1/(16*s^2) ≤ ε ∧ ε ≤ 1/16

/-- The tolerance interval is nonempty and lies in (0,1/16]. -/
theorem endpoints (hs : 1 ≤ s) :
    Accuracy s (1/(16*s^2)) ∧ Accuracy s (1/16) := by
  have h₁ : 1 ≤ s^2 := one_le_pow₀ hs
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16)
    (by linarith : (16:ℝ) ≤ 16*s^2)
  exact ⟨⟨le_rfl,h⟩,⟨h,le_rfl⟩⟩

/-- Every selected tolerance is strictly positive. -/
theorem Accuracy.pos (he : Accuracy s ε) (hs : 1 ≤ s) : 0 < ε := by
  have := zero_lt_one.trans_le hs
  exact lt_of_lt_of_le (by positivity) he.1

/-- At the selected scale, y is comparable to s⁴ uniformly
over the active or full-basis convention. -/
theorem height_scale (hs : 1 ≤ s) (hn : 0 < n) :
    let y := height (initial (valid hs).1 (valid hs).2) n
    speed/2*s^4 ≤ y ∧ y ≤ cap*s^4 := by
  have h := scales (valid hs).1 (valid hs).2 hn
  have hp := zero_lt_one.trans_le hs
  rw [show speed/(2*spacing s)=speed/2*s^4 by unfold spacing;field_simp,
    show cap/spacing s=cap*s^4 by unfold spacing;field_simp] at h
  exact h

/-- The ratio y t / ε grows at least linearly and at most
as s⁶ on the entire specified precision range. -/
theorem ratio (hs : 1 ≤ s) (he : Accuracy s ε)
    (h₁ : speed/2*s^4 ≤ y) (h₂ : y ≤ cap*s^4) :
    speed/2*s ≤ y ∧ y ≤ y*clock/ε ∧ y*clock/ε ≤ 16*cap*s^6 := by
  have hp := zero_lt_one.trans_le hs
  have hc := zero_lt_one.trans_le cap_one
  have hv := speed_pos
  have hy := lt_of_lt_of_le (by positivity) h₁
  have ht : 0 < clock := by linarith [clock_range.1]
  have hx : s ≤ s^4 := by simpa using pow_le_pow_right₀ hs (by decide : 1 ≤ 4)
  refine ⟨(mul_le_mul_of_nonneg_left hx (by positivity)).trans h₁,
    (le_div_iff₀ (he.pos hs)).mpr (mul_le_mul_of_nonneg_left (by linarith
      [clock_range.1,he.2]) hy.le),?_⟩
  rw [div_le_iff₀ (he.pos hs)]
  refine (mul_le_mul h₂ clock_range.2 ht.le (by positivity)).trans ?_
  exact (le_of_eq (by field_simp : cap*s^4*1 = 16*cap*s^6*(1/(16*s^2)))).trans
    (mul_le_mul_of_nonneg_left he.1 (by positivity))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
