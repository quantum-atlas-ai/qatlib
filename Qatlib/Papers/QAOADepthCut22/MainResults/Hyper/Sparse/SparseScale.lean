/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.RegularScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The sparse threshold and the regular satisfaction coefficient

The trimming charges in site units are O(t), whereas the sparse signal
is of order t². All such charges vanish after normalization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology

/-- The upper bound on the score gain in units of 1/t². -/
def adjusted (k t : ℕ) (θ : ℝ) :=
  (θ/(t:ℝ)^2/2 + 2*(1/(t:ℝ)) + 3*(1/(t:ℝ))^2) * ((k:ℝ)+1)

/-- Exact scaling of the finite obstruction. -/
theorem adjusted_eq (k : ℕ) {t : ℕ} (ht : 0 < t) (θ : ℝ) :
    adjusted k t θ = (ceiling k t θ - 1/2) * (t:ℝ)^2 := by
  unfold adjusted ceiling floorScore spare
  field_simp
  ring

variable {k : ℕ} {θ : ℕ → ℝ} {B : ℝ}
  (hθ : Tendsto (fun t : ℕ => θ t / (t:ℝ)^2) atTop (𝓝 (B / unitScale k)))
include hθ

/-- Combining both conventions gives B times the limiting unit scale. -/
theorem adjusted_limit :
    Tendsto (fun t => adjusted k t (θ t)) atTop (𝓝 (B * unitScale k)) := by
  have h : Tendsto (fun t : ℕ => (1:ℝ)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := (((hθ.div_const 2).add ((tendsto_const_nhds (x := (2:ℝ))).mul h)).add
      ((tendsto_const_nhds (x := (3:ℝ))).mul (h.pow 2))).mul
      (tendsto_const_nhds (x := ((k:ℝ)+1)))
  have hu := unit_pos k
  have he : B / unitScale k / 2 * ((k:ℝ)+1) = B * unitScale k := by
    field_simp
    rw [unit_sq]
    ring
  simpa only [adjusted,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,he] using ha

/-- In particular the finite satisfaction cutoff is eventually below one. -/
theorem ceiling_limit :
    Tendsto (fun t => ceiling k t (θ t)) atTop (𝓝 (1/2)) := by
  have hn : Tendsto (fun t : ℕ => (t:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h := ((adjusted_limit hθ).div_atTop hn).add (tendsto_const_nhds (x := (1/2:ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [adjusted_eq k ht,mul_div_cancel_right₀ _ (by positivity),sub_add_cancel]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
