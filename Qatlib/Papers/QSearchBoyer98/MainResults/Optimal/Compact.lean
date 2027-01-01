/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Unique
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Minimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Isolation of all near-optimal restart angles
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw

open Filter hiding pi
open Topology

variable {θ d z : ℝ} {j : ℕ}

/-- The total angular displacement of one attempt. -/
def rotation (θ : ℝ) (j : ℕ) := (2*(j:ℝ)+1)*θ

/-- A competitive attempt cannot be vanishingly short or reach a high
lobe, even allowing a fixed verification cost. -/
theorem compact (hθ : 0 < θ) (ht : θ < 1/10) (hd : 0 ≤ d)
    (hj : Allowed θ d j) (hc : scaled θ d j < 7/10) :
    rotation θ j ∈ Set.Icc (1/10:ℝ) 2 := by
  rw [scaled,div_lt_iff₀ hj.2] at hc
  have hp : prob θ j ≤ 1 := Real.sin_sq_le_one _
  have ha : θ*j < 7/10 := by linarith only [hc,hp,mul_nonneg hθ.le hd]
  refine ⟨?_,by unfold rotation;linarith only [ha,ht]⟩
  by_cases he : j = 0
  · subst j
    have h := hj.1.resolve_left (by omega)
    have hl : prob θ 0 ≤ θ^2 := by simpa [prob] using (Real.sin_sq_le_sq (x := θ))
    norm_num at hc
    nlinarith only [hc,hl,hθ,ht,mul_le_mul_of_nonneg_left h hθ.le]
  have hi : 0 < θ*j := by positivity
  by_contra! h
  have hs := short hθ (Nat.pos_of_ne_zero he)
    (by unfold rotation at h;linarith only [h,hθ])
  linarith only [hc,hs,hi,mul_nonneg hθ.le hd]

/-- An optimal attempt approaches the tangent even if there are ties
between neighbouring integers. -/
theorem small_gap (hz : Root z) (hθ : 0 < θ) (hd : 0 ≤ d) (hj : Allowed θ d j) :
    0 ≤ gap z (rotation θ j) ∧
      gap z (rotation θ j) ≤ 2*|scaled θ d j - coefficient z| + θ := by
  have he : scaled θ d j * prob θ j = θ*((j:ℝ)+d) := div_mul_cancel₀ _ hj.2.ne'
  have hp : prob θ j ≤ 1 := Real.sin_sq_le_one _
  let e := scaled θ d j - coefficient z
  have hu : e * prob θ j ≤ |e| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hj.2.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) hp)
  refine ⟨sub_nonneg.mpr (support hz (by unfold rotation;positivity)),?_⟩
  change rotation θ j - 2 * coefficient z * prob θ j ≤ 2*|e| + θ
  unfold e at hu ⊢
  unfold rotation
  linarith only [hu,he,mul_nonneg hθ.le hd]

/-- Compactness turns uniqueness of the positive contact into an actual
limit theorem for arbitrary sequences of near-optimal angles. -/
theorem concentrate (hz : Root z) {x : ℝ → ℝ}
    (hx : ∀ᶠ θ in 𝓝[>] (0:ℝ), x θ ∈ Set.Icc (1/10:ℝ) 2)
    (hg : Tendsto (fun θ => gap z (x θ)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (z/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let K := Set.Icc (1/10:ℝ) 2 ∩ {y | ε ≤ dist y (z/2)}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hv : K.Nonempty
  · have hc : Continuous (gap z) :=
      (show Differentiable ℝ (gap z) from fun y => (derivative z y).differentiableAt).continuous
    obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hv hc.continuousOn
    have hp : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) hy.1.1
    have hl : 0 < gap z y := by
      refine lt_of_le_of_ne (sub_nonneg.mpr (support hz hp.le)) ?_
      intro ht
      have e : ε ≤ dist y (z/2) := hy.2
      rw [gap_zero hz hp ht.symm,dist_self] at e
      exact he.not_ge e
    filter_upwards [hx,hg.eventually (gt_mem_nhds hl)] with θ hθ hu
    exact lt_of_not_ge fun h => hu.not_ge (hmin (show x θ ∈ K from ⟨hθ,h⟩))
  · filter_upwards [hx] with θ hθ
    exact lt_of_not_ge fun h => hv ⟨x θ,hθ,h⟩

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
