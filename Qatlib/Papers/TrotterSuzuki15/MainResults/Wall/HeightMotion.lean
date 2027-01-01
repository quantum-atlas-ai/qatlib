/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three generator norms along the exact trajectory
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

/-- Transport of the first derivative along the exact multiplier
group. It remains a smooth test at every time. -/
theorem gradient (u : Test δ) (s : ℝ) : diff (orbit u s).val =
    evolve id contDiff_id s (diff u.val + ((s:ℂ)*Complex.I) • u.val) := by
  let φ := fun x : ℝ => s*x
  have h : ContDiff ℝ ∞ φ := contDiff_const.mul contDiff_id
  apply Packet.ext
  intro x
  have he : deriv φ x = s := by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul s).deriv
  change diff (multiply (phasor φ) (phasor_smooth h) u.val) x =
    phasor φ x * (diff u.val + ((s:ℂ)*Complex.I) • u.val) x
  rw [diff_product,phasor_derivative h,he,add_eval,complex_eval]
  ring

/-- The total field commutes with its own physical flow. -/
theorem field_motion (u : Test δ) (s : ℝ) :
    (fieldOp δ (orbit u s)).val = evolve id contDiff_id s (fieldOp δ u).val :=
  (scalarFlow id contDiff_id).commutes u.val s

/-- The first active height is a norm of an affine function of time. -/
theorem forward_norm (u : Test δ) (s : ℝ) :
    ‖forward δ (orbit u s)‖ = ‖diff u.val + ((s:ℂ)*Complex.I) • u.val‖ := by
  change ‖diff (orbit u s).val‖ = _
  rw [gradient,LinearIsometryEquiv.norm_map]

/-- The other active height has the opposite affine slope. -/
theorem backward_norm (u : Test δ) (s : ℝ) :
    ‖backward δ (orbit u s)‖ = ‖(fieldOp δ u).val -
      (diff u.val + ((s:ℂ)*Complex.I) • u.val)‖ := by
  change ‖(fieldOp δ (orbit u s)).val - diff (orbit u s).val‖ = _
  rw [field_motion,gradient,← map_sub,LinearIsometryEquiv.norm_map]

/-- The central height is time independent. -/
theorem central_norm (u : Test δ) (s : ℝ) :
    ‖central δ (orbit u s)‖ = ‖u.val‖ := by
  rw [central_eval,norm_smul,Complex.norm_I,one_mul]
  exact orbit_norm u s

/-- All height measurements are continuous on the entire
physical time axis. -/
theorem measured_continuous (u : Test δ) (i : Fin 3) :
    Continuous (fun s => ‖basis δ i (orbit u s)‖) := by
  fin_cases i
  · change Continuous (fun s => ‖forward δ (orbit u s)‖)
    simp only [forward_norm]
    fun_prop
  · change Continuous (fun s => ‖backward δ (orbit u s)‖)
    simp only [backward_norm]
    fun_prop
  change Continuous (fun s => ‖central δ (orbit u s)‖)
  simp only [central_norm]
  exact continuous_const

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
