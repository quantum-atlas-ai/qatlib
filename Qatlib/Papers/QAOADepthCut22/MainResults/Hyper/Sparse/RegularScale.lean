/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Regular and sparse scales along the same large-degree sequence

The degree parameter is one below the filled degree. Multiplying the
satisfaction scale of Eq. (8.4) by t² gives a nonzero limit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology Sampling

/-- The regular degree parameter goes to infinity along the padding sequence. -/
theorem cutoff_grows : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have h₁ : t ≤ t^4 := Nat.le_self_pow (by decide) _
  have h₂ : 0 < t^3 := by positivity
  have := cutoff_succ ht
  change t ≤ cutoff t
  omega

/-- The added relative degree slack vanishes. -/
theorem relative_degree :
    Tendsto (fun t : ℕ => (cutoff t : ℝ) / (t:ℝ)^4) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℕ => (1:ℝ)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add h).sub (h.pow 4)
  simp only [add_zero,zero_pow (by decide : 4 ≠ 0),sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have he : (cutoff t : ℝ) + 1 = (t:ℝ)^4 + (t:ℝ)^3 := by
    exact_mod_cast cutoff_succ ht
  rw [eq_sub_of_add_eq he]
  field_simp

/-- Limiting scale after multiplying the satisfaction gain by t². -/
def unitScale (k : ℕ) := Real.sqrt (((k:ℝ)+1)/2)

/-- The limiting scale is positive for every arity. -/
theorem unit_pos (k : ℕ) : 0 < unitScale k := by unfold unitScale; positivity

/-- Square of the limiting scale in the Pauli-spin convention. -/
theorem unit_sq (k : ℕ) : unitScale k ^ 2 = ((k:ℝ)+1)/2 :=
  Real.sq_sqrt (by positivity)

/-- Conversion to the limiting coefficient of the regular tree. -/
theorem regular_scale (k : ℕ) :
    Tendsto (fun t : ℕ => scale k (cutoff t) * (t:ℝ)^2) atTop (𝓝 (unitScale k)) := by
  have h := (tendsto_const_nhds (x := ((k:ℝ)+1))).div
    ((tendsto_const_nhds (x := (2:ℝ))).mul relative_degree) (by norm_num)
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [Function.comp_def,Pi.div_apply,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have hd := cutoff_pos ht
  unfold scale
  rw [show (t:ℝ)^2 = Real.sqrt ((t:ℝ)^4) by
    rw [show (t:ℝ)^4 = ((t:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
