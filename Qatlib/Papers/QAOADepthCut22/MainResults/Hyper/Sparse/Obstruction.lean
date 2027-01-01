/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.SparseBound
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.SparseScale
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GapTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A depth obstruction from the sparse instance geometry

Fix the angles first and pass to the regular degree limit on the padded
sequence. Uniformity of the resulting constant allows the supremum over
angles at this point. The sparse geometric hypotheses do not depend on
depth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Topology Sampling

variable {k : ℕ} [NeZero k] {θ : ℕ → ℝ} {B : ℝ}
  (hθ : Tendsto (fun t : ℕ => θ t / (t:ℝ)^2) atTop (𝓝 (B / unitScale k)))
  (hG : ∀ᶠ t : ℕ in atTop, Geometry k t (θ t))
include hθ hG

/-- Every fixed pair of angle lists obeys the limiting bound. -/
theorem angle_bound {p : ℕ} (β γ : Fin p → ℝ) :
    (infiniteValue k β γ).re ≤ B := by
  have hv : Tendsto (fun t => (finiteValue k β γ (cutoff t)).re)
      atTop (𝓝 (infiniteValue k β γ).re) :=
    (Complex.continuous_re.tendsto _).comp ((Hyper.degree_limit k β γ).comp cutoff_grows)
  apply le_of_mul_le_mul_right _ (unit_pos k)
  apply le_of_tendsto_of_tendsto (hv.mul (regular_scale k)) (adjusted_limit hθ)
  filter_upwards [eventually_gt_atTop (0:ℕ),hG,(ceiling_limit hθ).eventually
    (Iio_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with t ht hg hc
  have h := sparse_bound ht hc.le hg β γ
  change (finiteValue k β γ (cutoff t)).re * (scale k (cutoff t) * (t:ℝ)^2) ≤ _
  rw [adjusted_eq k ht]
  unfold target at h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (sq_nonneg _)

/-- The same bound holds for the angle supremum, simultaneously for
all finite depths. No maximizing angles are needed. -/
theorem optimized_bound (p : ℕ) : best k p ≤ B := by
  apply ciSup_le
  rintro ⟨β,γ⟩
  exact angle_bound hθ hG β γ

/-- A strict gap at the sparse energy threshold proves the depth-limit
nonconvergence in Section 8.6. -/
theorem obstruction {P : ℝ} (hp : 0 < P) (hb : B < P) :
    ¬ Tendsto (fun p => best k p / P) atTop (𝓝 1) := by
  intro h
  have hs := h.eventually (Ioi_mem_nhds ((div_lt_one hp).mpr hb))
  obtain ⟨p,hp'⟩ := hs.exists
  exact (div_le_div_of_nonneg_right (optimized_bound hθ hG p) hp.le).not_gt hp'

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
