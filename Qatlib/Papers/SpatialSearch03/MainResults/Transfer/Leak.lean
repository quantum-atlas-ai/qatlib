/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Controlling the tail of a putative high-fidelity transfer

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

/-- Every coordinate of a normalized state has modulus at most one. -/
theorem coordinate_unit {ι : Type} [Fintype ι] {v : QState ι} (hv : Normalized v)
    (x : ι) : ‖v x‖ ≤ 1 := by
  have hx := single_le_sum (f:=fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  rw [hv] at hx
  nlinarith

/-- Near-unit probability at w makes the remaining vector small in
every coordinate. -/
theorem coordinate_tail (w : V n d) {v : QState (V n d)} (hv : Normalized v)
    {r : ℝ} (hr : 0 ≤ r) (hf : 1-r^2 ≤ ‖v w‖^2) (x : V n d) :
    ‖(v - v w • Ket w) x‖ ≤ r := by
  by_cases h : x = w
  · simpa [h] using hr
  have hu := sum_le_sum_of_subset_of_nonneg (f:=fun j => ‖v j‖^2)
    (subset_univ ({x,w} : Finset (V n d))) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert (by simpa using h),sum_singleton,hv] at hu
  have hx : ‖v x‖ ≤ r := le_of_sq_le_sq (by linarith) hr
  simpa [Qatlib.Foundations.PureStateMath.Ket,h] using hx

/-- The large coordinate forces a correspondingly large kinetic
amplitude one step away, up to the small off-site tail. -/
theorem neighbor_cost (hn : 1 < n) (w : V n d) (j : Fin d)
    {v : QState (V n d)} (hv : Normalized v)
    {r : ℝ} (hr : 0 ≤ r) (hf : 1-r^2 ≤ ‖v w‖^2) :
    ‖v w‖ ≤ ‖(periodicLap n d *ᵥ v) (w+step n j)‖ + 4*d*r := by
  let x := w+step n j
  have hu := stencil_bound _ (coordinate_tail w hv hr hf) x
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hu
  have he := (abs_norm_sub_norm_le _ _).trans hu
  rw [norm_mul] at he
  have hh := le_mul_of_one_le_right (norm_nonneg (v w)) (neighbor_entry hn w j)
  change ‖v w‖ ≤ ‖(periodicLap n d *ᵥ v) x‖ + 4*d*r
  change ‖v w‖ ≤ ‖v w‖ * ‖(periodicLap n d *ᵥ Ket w) x‖ at hh
  linarith [(abs_le.mp he).1]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
