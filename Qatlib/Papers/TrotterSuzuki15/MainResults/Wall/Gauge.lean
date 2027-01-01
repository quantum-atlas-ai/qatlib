/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Transport
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform operator control of the small discontinuous gauge
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- The wrapped multiplier extends to an ambient unitary. -/
def wrap (hd : 0 < δ) := lift hd (switcher δ 1)

/-- Its action on the dense punctured domain is exact. -/
theorem wrap_test (hd : 0 < δ) (w : Test δ) :
    wrap hd (w.val : Ambient) = ((twist δ 1 w).val : Ambient) :=
  lift_test hd (switcher δ 1) w

/-- The inverse multiplier has the opposite sign. -/
theorem unwrap_test (hd : 0 < δ) (w : Test δ) :
    (wrap hd).symm (w.val : Ambient) = ((twist δ (-1) w).val : Ambient) := by
  apply (wrap hd).injective
  rw [LinearIsometryEquiv.apply_symm_apply,wrap_test,
    show twist δ 1 (twist δ (-1) w) = w by simpa using twist_cancel (-1) w]

/-- A phase with an arbitrary real angle θ differs from one
in norm by at most |θ|. -/
theorem phasor_le (a : ℝ) :
    ‖Complex.exp ((a:ℂ)*Complex.I) - 1‖ ≤ |a| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Uniform smallness of the wrapped phase on all vectors.
The same assertion passes from the tests to the completion. -/
theorem wrap_dist (hd : 0 < δ) (z : Ambient) :
    dist (wrap hd z) z ≤ δ/2*‖z‖ := by
  refine (ambient_dense hd).induction_on (p := fun x => dist (wrap hd x) x ≤ δ/2*‖x‖)
    z (isClosed_le ((wrap hd).continuous.dist continuous_id) ?_) ?_
  · exact continuous_const.mul continuous_norm
  intro w
  change dist (wrap hd (w.val : Ambient)) w.val ≤ _
  rw [wrap_test,dist_eq_norm,← Completion.coe_sub,Completion.norm_coe]
  change ‖(twist δ 1 w).val - w.val‖ ≤ δ/2 * ‖(w.val : Ambient)‖
  rw [Completion.norm_coe]
  refine Packet.dominated (by positivity) fun x => ?_
  rw [sub_eval,twist_eval,← sub_one_mul,norm_mul]
  have h : ‖phasor (ramp δ 1) x - 1‖ ≤ δ/2 := by
    rw [phasor,ramp,one_mul]
    exact (phasor_le _).trans (saw_le hd _)
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The same uniform estimate holds for the inverse. -/
theorem unwrap_dist (hd : 0 < δ) (z : Ambient) :
    dist ((wrap hd).symm z) z ≤ δ/2*‖z‖ := by
  rw [← (wrap hd).dist_map ((wrap hd).symm z) z,LinearIsometryEquiv.apply_symm_apply,
    dist_comm]
  exact wrap_dist hd z

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
