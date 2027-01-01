/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Coefficients
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling the number of exposed high-level vertices

The reciprocal factorial dominates every fixed exponential growth
rate. This gives both a finite-population bound and a justified
exchange of the limit and the sum without a small-angle condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Filter Topology

private theorem envelope (B C : ℝ) :
    HasSum (fun k : ℕ => B * (C^k / k.factorial)) (B * Real.exp C) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp C).mul_left B

private theorem term_le {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) (k : ℕ)
    {z : ℂ} {B C : ℝ} (hz : ‖z‖ ≤ B * C^k) :
    ‖(m.choose k : ℂ) / (n:ℂ)^k * z‖ ≤ B * (C^k / k.factorial) := by
  rw [norm_mul]
  refine (mul_le_mul (coefficient_bound hm hn k) hz (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- An exponential bound valid for every population m ≤ n with n > 0. -/
theorem series_bound {m n : ℕ} (hm : m ≤ n) (hn : 0 < n) {v : ℕ → ℂ}
    {B C : ℝ} (hv : ∀ k, ‖v k‖ ≤ B * C^k) :
    ‖∑' k : ℕ, (m.choose k : ℂ) / (n:ℂ)^k * v k‖ ≤ B * Real.exp C :=
  tsum_of_norm_bounded (envelope B C) (fun k => term_le hm hn k (hv k))

/-- Sum the limiting series for a fixed number r of distinguished sites. -/
theorem series_limit (r : ℕ) {v : ℕ → ℕ → ℂ} {w z : ℂ} {B C : ℝ}
    (he : ∀ k, Tendsto (fun n => v n k) atTop (𝓝 (w * z^k)))
    (hv : ∀ᶠ n in atTop, ∀ k, ‖v n k‖ ≤ B * C^k) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, ((n-r).choose k : ℂ) / (n:ℂ)^k * v n k)
      atTop (𝓝 (w * Complex.exp z)) := by
  have h : HasSum (fun k : ℕ => w * (z^k / k.factorial)) (w * Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).mul_left w
  rw [← h.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (envelope B C).summable ?_ ?_
  · intro k
    have hk := (coefficient_limit r k).mul (he k)
    simpa only [show (1/(k.factorial:ℂ)) * (w*z^k) = w * (z^k/k.factorial) by ring] using hk
  · filter_upwards [eventually_gt_atTop (0:ℕ),hv] with n hn hbound k
    exact term_le (Nat.sub_le n r) hn k (hbound k)

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
