/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The derivative of the limiting physical evolution
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]


variable {F : ℕ → Flow V} {v w : V} {U : ℝ → Gate V}

/-- A Lipschitz comparison for the limiting action against
one approximating group. The comparison constant is exactly
the discrepancy of the two infinitesimal actions on v. -/
theorem compare_limit
    (hc : ∀ n m t, (F m).gen ((F n).act t v) = (F n).act t ((F m).gen v))
    (hw : Tendsto (fun n => (F n).gen v) atTop (𝓝 w))
    (hu : ∀ t, Tendsto (fun n => (F n).act t v) atTop (𝓝 (U t v)))
    (m : ℕ) (t : ℝ) :
    dist (U t v) ((F m).act t v) ≤ |t| * ‖w - (F m).gen v‖ := by
  refine le_of_tendsto_of_tendsto ((hu t).dist tendsto_const_nhds)
    ((hw.sub tendsto_const_nhds).norm.const_mul |t|) (Eventually.of_forall fun n => ?_)
  exact flow_distance (F m) (F n).act v ((F n).gen v) ((F n).zero v)
    ((F n).velocity v) (hc n m) t

/-- The linear remainder of the limit is controlled by the
remainder of any single approximant and two velocity errors. -/
theorem compare_remainder (g : Flow V) (u v w : V) (s : ℝ)
    (h : dist u (g.act s v) ≤ |s| * ‖w-g.gen v‖) :
    ‖u-v-s • w‖ ≤ ‖g.act s v-v-s • g.gen v‖ + 2 * |s| * ‖w-g.gen v‖ := by
  rw [dist_eq_norm] at h
  have he : u-v-s • w =
      (g.act s v-v-s • g.gen v) + ((u-g.act s v) - s • (w-g.gen v)) := by
    rw [smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith

/-- Passing from bounded approximations to a prescribed
derivative at the origin needs no uniform bound on the
operator norms of their generators. -/
theorem limit_derivative
    (hc : ∀ n m t, (F m).gen ((F n).act t v) = (F n).act t ((F m).gen v))
    (hw : Tendsto (fun n => (F n).gen v) atTop (𝓝 w))
    (hu : ∀ t, Tendsto (fun n => (F n).act t v) atTop (𝓝 (U t v)))
    (hz : U 0 v = v) :
    HasDerivAt (fun t => U t v) w 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc₀
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hw (c/3) (by positivity)).exists
  rw [dist_comm,dist_eq_norm] at hm
  have h₀ := (F m).origin v
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at h₀
  filter_upwards [h₀ (show 0 < c/3 by positivity)] with s hs
  rw [zero_add,hz,Real.norm_eq_abs]
  rw [zero_add,(F m).zero,Real.norm_eq_abs] at hs
  refine (compare_remainder (F m) _ v w s (compare_limit hc hw hu m s)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hm.le (abs_nonneg s)]

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
