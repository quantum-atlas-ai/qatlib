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
# A unique target with a common-domain orbit at every time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}

/-- All exact trajectories of common-domain states stay in it,
at every real time. Only the summand groups need larger cores. -/
def orbit (w : Test δ) (s : ℝ) : Test δ :=
  ⟨evolve id contDiff_id s w.val,mul_mem (u := fun x => Complex.exp (((s*x:ℝ):ℂ)*Complex.I))
    w.property (fun _ => rfl)⟩

/-- The exact ambient state on a test input. -/
theorem target_test (w : Test δ) (s : ℝ) :
    target s (w.val : Ambient) = ((orbit w s).val : Ambient) :=
  extend_coe (evolve id contDiff_id s) w.val

/-- Input norm is conserved along the entire exact trajectory. -/
theorem orbit_norm (w : Test δ) (s : ℝ) : ‖(orbit w s).val‖ = ‖w.val‖ :=
  (evolve id contDiff_id s).norm_map w.val

/-- The exact trajectory starts at the prescribed test input. -/
theorem orbit_zero (w : Test δ) : orbit w 0 = w := by
  apply Subtype.ext
  exact (scalarFlow id contDiff_id).zero w.val

/-- Uniqueness of the target with the prescribed sum derivative.
Relative motion is constant on every test state. -/
theorem stationary (h : Realizes (forward δ + backward δ) U)
    (w : Test δ) (t : ℝ) :
    HasDerivAt (fun s => U (-s) (target s (w.val : Ambient))) 0 t := by
  let v := orbit w t
  have ht := target_realizes δ
  have hd := (ht.2.2.2 v).sub (h.2.2.2 v)
  rw [sub_self,hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hd
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hd hc] with s hs
  have hx : U (-t) (v.val : Ambient) = U (-(t+s)) (U s (v.val : Ambient)) := by
    rw [← h.2.2.1,show -(t+s)+s = -t by ring]
  change ‖U (-(t+s)) (target (t+s) (w.val : Ambient)) - U (-t) (target t w.val) -
    s • (0 : Ambient)‖ ≤ _
  rw [show target (t+s) (w.val : Ambient) = target s (v.val : Ambient) by
    rw [add_comm t,ht.2.2.1,target_test],target_test w t,hx,smul_zero,sub_zero,← map_sub,
    LinearIsometryEquiv.norm_map]
  simpa only [Pi.sub_apply,zero_add,ht.2.1,h.2.1,sub_self,smul_zero,sub_zero] using hs

/-- The sum group is uniquely determined by the common
domain alone, without selecting any additional boundary data. -/
theorem unique_target (hd : 0 < δ) (h : Realizes (forward δ + backward δ) U) : U = target := by
  funext t
  apply LinearIsometryEquiv.ext
  intro z
  refine (ambient_dense hd).induction_on (p := fun x => U t x = target t x) z
    (isClosed_eq (U t).continuous (target t).continuous) (fun w => ?_)
  have he := is_const_of_deriv_eq_zero (fun s => (stationary h w s).differentiableAt)
    (fun s => (stationary h w s).deriv) 0 t
  rw [neg_zero,h.2.1,(target_realizes δ).2.1] at he
  exact (congrArg (U t) he).trans (by rw [← h.2.2.1,add_neg_cancel,h.2.1]; rfl)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
