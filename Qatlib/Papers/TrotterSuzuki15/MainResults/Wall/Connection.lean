/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Gauge
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual reverse generator on the common operator domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}

/-- On each complementary interval the signed phase has
the same derivative as the underlying signed quadratic. -/
theorem ramp_derivative (h : detector δ x ≠ 0) (a : ℝ) :
    HasDerivAt (ramp δ a) (a*x) x := by
  obtain ⟨c,hc⟩ := smooth_cell h
  have hh : HasDerivAt (fun y => bowl y-c) x x := by
    unfold bowl
    convert (((((hasDerivAt_id' x).pow 2).sub_const 1).div_const 2).sub_const c) using 1
    ring
  refine (hh.const_mul a).congr_of_eventuallyEq ?_
  filter_upwards [hc] with y hy
  rw [ramp,hy]

/-- Differentiation through the discontinuous multiplier is valid
on every test packet, also at excluded points. -/
theorem twist_diff (w : Test δ) (a x : ℝ) :
    diff (twist δ a w).val x = phasor (ramp δ a) x *
      (((a*x:ℝ):ℂ)*Complex.I*w.val x + diff w.val x) := by
  by_cases hx : detector δ x = 0
  · have h₁ : (twist δ a w).val ∈ domain δ := (twist δ a w).property
    have h₂ : w.val ∈ domain δ := w.property
    rw [(diff_mem h₁ x hx).self_of_nhds,(diff_mem h₂ x hx).self_of_nhds,
      (h₂ x hx).self_of_nhds,mul_zero,add_zero,mul_zero]
  have hp := (((ramp_derivative hx a).ofReal_comp.mul_const Complex.I).cexp).mul
    (w.val.derivative x)
  rw [((twist δ a w).val.derivative x).unique hp]
  unfold phasor
  ring

/-- On the common domain the reverse derivative, transported
by the gauge, is exactly the second active generator. -/
theorem connection (w : Test δ) :
    -diff (twist δ (-1) w).val = (twist δ (-1) (backward δ w)).val := by
  apply Packet.ext
  intro x
  rw [neg_eval,twist_diff,twist_eval]
  change _ = _ * (((x:ℂ)*Complex.I*w.val x) - diff w.val x)
  push_cast
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
