/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.SampleLimit

@[expose] public section

/-!
# A sufficient condition for the final comparison of Section 8.6

First take the size limit at fixed depth, angles and degree. Then take
the degree limit at those same angles. Only at that point optimize
over the angles. A loss that survives this order of limits gives the
claimed failure to converge. No regular-model overlap gap is assumed
to imply these quantitative sampling hypotheses by itself.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Filter Topology

variable {p k : ℕ} [NeZero k]

/-- Optimizing after the degree limit, with a supremum to avoid
presupposing that the best parameters are attained. -/
def best (k p : ℕ) [NeZero k] : ℝ :=
  ⨆ a : (Fin p → ℝ) × (Fin p → ℝ), (infiniteValue k a.1 a.2).re

/-- For one fixed angle pair, finite-degree sampling bounds
pass to the limiting coefficient along increasing degree. -/
theorem degree_bound (β γ : Fin p → ℝ) {B : ℕ → ℝ} {b : ℝ}
    (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ᶠ D in atTop, 0 ≤ B D ∧ sampleBound β γ k D (B D)) :
    (infiniteValue k β γ).re ≤ b := by
  have he : Tendsto (fun D => (finiteValue k β γ D).re) atTop
      (𝓝 (infiniteValue k β γ).re) :=
    (Complex.continuous_re.tendsto _).comp (Hyper.degree_limit k β γ)
  apply le_of_tendsto_of_tendsto he hb
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with D hD hi
  exact finite_bound β γ hD hi.1 hi.2

/-- At a given depth even angle-dependent degree thresholds are
permitted, provided the limiting upper bound is common. -/
theorem best_le {b : ℝ}
    (h : ∀ β γ : Fin p → ℝ, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 b) ∧
      ∀ᶠ D in atTop, 0 ≤ B D ∧ sampleBound β γ k D (B D)) :
    best k p ≤ b := by
  refine ciSup_le fun a => ?_
  obtain ⟨B,hb,hB⟩ := h a.1 a.2
  exact degree_bound a.1 a.2 hb hB

/-- A common strict asymptotic loss along unboundedly many depths
already precludes convergence of Eq. (8.24) divided by P to one.
The cutoff constant and the large-girth probability may both shrink
as the degree or depth increases. -/
theorem not_optimal {P b : ℝ} (hP : 0 < P) (hb : b < P)
    (h : ∃ᶠ p : ℕ in atTop, ∀ β γ : Fin p → ℝ,
      ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 b) ∧
        ∀ᶠ D in atTop, 0 ≤ B D ∧ sampleBound β γ k D (B D)) :
    ¬ Tendsto (fun p => best k p / P) atTop (𝓝 1) := by
  intro hs
  have hlt : b / P < 1 := (div_lt_one hP).mpr hb
  obtain ⟨p,hp,hlo⟩ := (h.and_eventually (hs.eventually (Ioi_mem_nhds hlt))).exists
  exact (div_le_div_of_nonneg_right (best_le hp) hP.le).not_gt hlo

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
