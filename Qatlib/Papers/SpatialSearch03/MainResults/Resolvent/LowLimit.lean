/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ModeKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Subcritical second-moment asymptotics with the exact leading constant

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- The normalized finite second moment, expressed on the fixed frequency
space. The representation includes the entire reciprocal lattice. -/
theorem modeKernel_second [NeZero n] (hd : d ≤ 3) :
    (∑' m : Frequency d, (modeKernel n m)^2) / (2*π)^4 =
      latSum2 n d / (n:ℝ)^(4-d) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have he : (n:ℝ)^d * (n:ℝ)^(4-d) = (n:ℝ)^4 := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : d ≤ 4)]
  have hr := modeKernel_tsum n d (fun z => z^2) (by norm_num)
  rw [hr]
  calc
    _ = (∑ v ∈ rest n d, (energy v)⁻¹ ^ 2) / (n:ℝ)^4 := by
      rw [sum_div,sum_div]
      refine sum_congr rfl fun v hv => ?_
      have hp := rest_pos hv
      field_simp
      ring
    _ = _ := by
      rw [second_sum,← he]
      field_simp

/-- Dominated convergence for the rescaled squared reciprocal spectrum. -/
theorem modeKernel_second_limit (hd : d ≤ 3) :
    Tendsto (fun n : ℕ => (∑' m : Frequency d, (modeKernel n m)^2) / (2*π)^4)
      atTop (𝓝 (secondConstant d)) := by
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence
    ((inverseFourth_summable hd).mul_left ((4 * π^2)^2))
    (fun m => (modeKernel_limit m).pow 2) ?_) _
  filter_upwards [eventually_gt_atTop 0] with n hn m
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact modeKernel_square hn m

/-- Equation (38) at j = 2 and d = 1, 2, 3, with c from (39).
The normalized finite sum divided by the proposed leading term tends to one. -/
theorem low_second_asymptotic (hd : d ≤ 3) (hp : 0 < d) {η : ℝ} (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      |latSum2 n d / (secondConstant d * (n:ℝ)^(4-d)) - 1| < η := by
  have hc := secondConstant_pos hd hp
  have h := (modeKernel_second_limit hd).div_const (secondConstant d)
  rw [div_self hc.ne'] at h
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h η he)
  refine ⟨n₀,?_⟩
  intro n hn inst
  have hu := h₀ n hn
  rw [Real.dist_eq,modeKernel_second hd] at hu
  have hr : latSum2 n d / (secondConstant d * (n:ℝ)^(4-d)) =
      latSum2 n d / (n:ℝ)^(4-d) / secondConstant d := by ring
  rwa [hr]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
