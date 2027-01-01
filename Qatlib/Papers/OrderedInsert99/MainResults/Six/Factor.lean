/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Ball
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact real factor with rationally enclosed coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



open scoped NNReal

theorem solve : ∃ x : Vec, ‖x‖ ≤ radius ∧ adjust x = x := by
  let s := Metric.closedBall (0:Vec) radius
  have hs : ∀ x : Vec, x ∈ s ↔ ‖x‖ ≤ radius := fun x => by
    simp [s, Metric.mem_closedBall]
  have hc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hm : Set.MapsTo adjust s s := fun x hx => (hs _).mpr (into ((hs x).mp hx))
  have hk : ContractingWith (1/2 : ℝ≥0) (hm.restrict adjust s s) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (adjust x.val) (adjust y.val) ≤ ((1/2:ℝ≥0):ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    simpa using lipschitz ((hs _).mp x.property) ((hs _).mp y.property)
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint' hc hm hk
    (Metric.mem_closedBall_self radius_pos.le) (edist_ne_top _ _)
  exact ⟨x, (hs x).mp hx, hfix⟩

/-- The six equations of the example and a 10⁻⁹ enclosure of each real
coefficient hold simultaneously, without any assumed numerical root. -/
theorem factor_exists : ∃ v : Vec,
    (∀ i, pair v v i = (target i:ℝ)/6) ∧
    (∀ i, |v i - center i| ≤ 1 / 1000000000) := by
  obtain ⟨x, hx, he⟩ := solve
  refine ⟨center + offset x, fun i => ?_, fun i => ?_⟩
  · have hv := congrFun he i
    rw [adjust, residual] at hv
    rw [expansion]
    linarith only [hv]
  · rw [Pi.add_apply, add_sub_cancel_left]
    exact (entry (offset x) i).trans (small_offset hx)

end Qatlib.Papers.OrderedInsert99.MainResults.Six
