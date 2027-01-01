/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The gauge action on the punctured domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}

/-- The signed wrapped phase used to change the extension of
the inverse translation. -/
def ramp (δ a x : ℝ) := a * saw δ x

/-- The multiplier can have jumps, but every test function
vanishes in an open neighborhood of each jump. -/
theorem smooth_product (w : Test δ) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => phasor (ramp δ a) x * w.val x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : detector δ x = 0
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [w.property x hx] with y hy
    rw [hy,mul_zero]
  obtain ⟨c,hc⟩ := smooth_cell hx
  have h : ContDiff ℝ ∞ (fun y => a*(bowl y-c)) := by unfold bowl; fun_prop
  refine ((phasor_smooth h).mul w.val.smooth).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hc] with y hy
  simp only [phasor,ramp,hy]

/-- Multiplication by a signed wrapped phase preserves the
common test domain in both directions. -/
def twist (δ a : ℝ) (w : Test δ) : Test δ :=
  let f := packet _ (smooth_product w a) w.val.compact.mul_left
  ⟨f,mul_mem (u := phasor (ramp δ a)) w.property (fun _ => rfl)⟩

/-- Pointwise value of the signed test-domain multiplier. -/
theorem twist_eval (a : ℝ) (w : Test δ) (x : ℝ) :
    (twist δ a w).val x = phasor (ramp δ a) x * w.val x := rfl

/-- Opposite signs give inverse maps on the common domain. -/
theorem twist_cancel (a : ℝ) (w : Test δ) : twist δ (-a) (twist δ a w) = w := by
  apply Subtype.ext
  apply Packet.ext
  intro x
  rw [twist_eval,twist_eval,show ramp δ (-a) = -ramp δ a by
    funext y;exact neg_mul _ _,← mul_assoc,phasor_cancel,one_mul]

/-- Unitary multiplication on the common punctured domain. -/
def switcher (δ a : ℝ) : Gate (Test δ) where
  toFun := twist δ a
  invFun := twist δ (-a)
  left_inv := twist_cancel a
  right_inv := by intro w; simpa only [neg_neg] using twist_cancel (-a) w
  map_add' := by
    intro f g
    apply Subtype.ext
    exact Packet.ext (fun x => mul_add _ _ _)
  map_smul' := by
    intro c f
    apply Subtype.ext
    exact Packet.ext (fun x => mul_left_comm _ _ _)
  norm_map' := by
    intro w
    change ‖(twist δ a w).val‖ = ‖w.val‖
    refine Packet.equal_norm fun x => ?_
    rw [twist_eval,norm_mul,phasor_norm,one_mul]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
