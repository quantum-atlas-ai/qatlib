/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact three-pulse realization for the smooth alternative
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

/-- The unwrapped quadratic is smooth on the whole real line. -/
theorem smooth_bowl : ContDiff ℝ ∞ bowl := by unfold bowl; fun_prop

/-- Its derivative is exactly the position coordinate. -/
theorem deriv_bowl : deriv bowl = id := by
  funext x
  suffices h : HasDerivAt bowl x x from h.deriv
  unfold bowl
  convert (((hasDerivAt_id' x).pow 2).sub_const 1).div_const 2 using 1
  ring

/-- A different realization of the same restricted reverse
generator, preserving all smooth packets. -/
def smoothReverse (s : ℝ) : Gate Ambient := extend (Gauge.twist bowl smooth_bowl s)

/-- On the test packets this group realizes the same derivative
as the specified gauge group. -/
theorem smooth_realizes (δ : ℝ) : Realizes (backward δ) smoothReverse := by
  refine realization (reverseDrift bowl smooth_bowl) (fun u => ?_)
  apply Packet.ext
  intro x
  change ((potential (deriv bowl) (smooth_bowl.deriv') - diff) u.val) x =
    (potential id contDiff_id u.val - diff u.val) x
  rw [LinearMap.sub_apply,sub_eval,sub_eval,potential_eval,potential_eval,deriv_bowl]

/-- The smooth realization makes a symmetric three-factor
product exact directly on the packet domain. -/
theorem packet_exact (v : Packet) (t : ℝ) :
    translation (t/2) (Gauge.twist bowl smooth_bowl t (translation (t/2) v)) =
      evolve id contDiff_id t v := by
  apply Packet.ext
  intro x
  rw [translation_eval,Gauge.twist_apply,phase_inverse,phase_eval,translation_eval,phase_eval,
    translation_eval,evolve_eval,id_eq,show x+t/2+-t+t/2=x by ring,← mul_assoc]
  unfold phasor
  rw [← Complex.exp_add]
  congr 2
  simp only [Pi.neg_apply,bowl]
  push_cast
  ring

/-- On the entire ambient space three pulses realize the
target exactly if the unwrapped smooth extension is selected. -/
theorem smooth_exact (t : ℝ) :
    product [right (t/2),smoothReverse t,right (t/2)] = target t := by
  apply LinearIsometryEquiv.ext
  intro z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (product _).continuous (target t).continuous
  | ih v =>
    change extend (translation (t/2)) (extend (Gauge.twist bowl smooth_bowl t)
      (extend (translation (t/2)) (v : Ambient))) = extend (evolve id contDiff_id t) v
    rw [extend_coe,extend_coe,extend_coe,extend_coe,packet_exact]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
