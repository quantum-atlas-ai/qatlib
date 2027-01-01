/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonzero derivative scale of the normalized packets
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- A fixed nonzero scale used to measure the derivative of
every compressed test input. -/
def speed := ‖diff input‖

/-- The reference packet cannot have identically zero derivative. -/
theorem speed_pos : 0 < speed := by
  apply norm_pos_iff.mpr
  intro hh
  have he := is_const_of_deriv_eq_zero
    (fun x => (input.derivative x).differentiableAt)
    (fun x => by rw [(input.derivative x).deriv,hh,zero_eval]) 0 1
  have h₀ : input 0 ≠ 0 := by
    rw [input,real_eval,seed_one,mul_one]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero seed_positive.ne')
  apply h₀
  rw [he,input,real_eval,cutoff_eval,seed.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero,abs_one]
    change 1/300 ≤ (1:ℝ)
    norm_num),Complex.ofReal_zero,mul_zero]

/-- Translation does not affect the norm of the derivative. -/
theorem shifted_cost (s : ℝ) (f : Packet) : ‖diff (translation s f)‖ = ‖diff f‖ := by
  change ‖drift.gen (drift.act s f)‖ = _
  rw [drift.commutes,LinearIsometryEquiv.norm_map]
  rfl

/-- The reference packet compressed to scale δ has derivative
norm exactly speed/δ. -/
theorem speed_packet (hd : 0 < δ) :
    ‖diff (localPacket hd)‖ = speed/δ := by
  rw [localPacket,shifted_cost,compress_cost]
  rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
