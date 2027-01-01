/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# All inverse moments below the critical dimension

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Dominated convergence applies to all integer powers with d < 2p. -/
theorem modeKernel_power_limit (hd : d < 2*p) :
    Tendsto (fun n : ℕ => (∑' m : Frequency d, (modeKernel n m)^p) / (2*π)^(2*p))
      atTop (𝓝 (powerConstant d p)) := by
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence
    ((frequencyPower_summable hd).mul_left ((4 * π^2)^p))
    (fun m => (modeKernel_limit m).pow p) ?_) _
  filter_upwards [eventually_gt_atTop 0] with n hn m
  have h := modeKernel_bounds hn m
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1 p),frequencyPower,← mul_pow]
  exact pow_le_pow_left₀ h.1 h.2 _

/-- The ratio in (38) tends to one with precisely the series (39).
The statement covers all positive dimensions and all positive orders
satisfying d < 2p. The implicit side threshold depends only on d, p and η. -/
theorem singular_moment_law (hd : d < 2*p) (hp : 0 < d) {η : ℝ} (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      |latticePower n d p / (powerConstant d p * (n:ℝ)^(2*p-d)) - 1| < η := by
  have hc := powerConstant_pos hd hp
  have h := (modeKernel_power_limit hd).div_const (powerConstant d p)
  rw [div_self hc.ne'] at h
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h η he)
  refine ⟨n₀,?_⟩
  intro n hn inst
  have hu := h₀ n hn
  rw [Real.dist_eq,modeKernel_power hd] at hu
  have hr : latticePower n d p / (powerConstant d p * (n:ℝ)^(2*p-d)) =
      latticePower n d p / (n:ℝ)^(2*p-d) / powerConstant d p := by ring
  rwa [hr]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
