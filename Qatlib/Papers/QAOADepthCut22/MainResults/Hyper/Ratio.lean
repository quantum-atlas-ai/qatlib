/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Binary
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.WorstCase
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.EnsembleBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Asymptotic comparison on the satisfiable binary instance

For a fixed pair of angle lists, the scaled excess over one half
is exactly the scaled MaxCut value at every positive degree. The
upper bound from the given ensemble limits holds up to an arbitrarily
small additive allowance in the coefficient. The threshold can depend
on the pair of angles. In particular the argument applies to any
fixed maximizer of the limiting objective, without asserting uniform
convergence over angles chosen separately at each degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Filter Topology MeasureTheory

variable {p : ℕ} (β γ : Fin p → ℝ)

/-- The factor in Eq. (8.4) becomes the MaxCut normalization. -/
theorem binary_fraction {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Nonempty E] {H : E → Finset V}
    (J : E → Bool) {D : ℕ} (hu : uniform H 1) (hd : regular H D)
    (hg : largeGirth H p) (hD : 0 < D) :
    fraction H J D β γ = 1/2 + (nuPF β γ D).re / Real.sqrt D := by
  have he := finite_formula J β γ hu hd hg hD
  have hs : Real.sqrt ((((1:ℕ):ℝ)+1) / (2*(D:ℝ))) = (Real.sqrt D)⁻¹ := by
    rw [show (((1:ℕ):ℝ)+1) / (2*(D:ℝ)) = (D:ℝ)⁻¹ by push_cast; field_simp;norm_num,
      Real.sqrt_inv]
  rw [hs,binary_finite,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast;rfl] at he
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,← div_eq_mul_inv] using congrArg Complex.re he

/-- The large-degree statement with its quantifiers displayed.
One threshold works for all signs and all eligible graphs at a
fixed angle pair. -/
theorem ratio_limit {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Nonempty E] {H : E → Finset V} (_ : uniform H 1)
      (_ : regular H D) (_ : largeGirth H p) (J : E → Bool),
      |Real.sqrt D * (fraction H J D β γ - 1/2) - (nuPInf β γ).re| < δ := by
  have hl : Tendsto (fun D => (nuPF β γ D).re) atTop (𝓝 (nuPInf β γ).re) := by
    have h := degree_limit 1 β γ
    rw [binary_infinite,show finiteValue 1 β γ = _ from funext (binary_finite β γ)] at h
    exact (Complex.continuous_re.tendsto _).comp h
  filter_upwards [eventually_gt_atTop (0:ℕ),(Metric.tendsto_nhds.mp hl) δ hδ]
    with D hD hd'
  intro V E _ _ _ _ _ H hu hd hg J
  rw [binary_fraction β γ J hu hd hg hD,add_sub_cancel_left,
    mul_div_cancel₀ _ (show Real.sqrt (D:ℝ) ≠ 0 by positivity)]
  rwa [Real.dist_eq] at hd'

/-- Section 8.1 with the two ensemble inputs and the order of
limits made explicit. For any fixed angle lists, the all-positive
instance has optimum one, and its expected fraction is bounded by
one half plus (P+δ)/√D at all sufficiently large D. -/
theorem satisfiable_ratio {Ω : Type} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (C : (n : ℕ) → Ω → (Fin n → Bool) → ℝ) {P δ : ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => Ensemble.output β γ (C n ω)) (μ n) ∧
      Integrable (fun ω => Ensemble.optimum (C n ω)) (μ n))
    (hv : Tendsto (fun n => (Ensemble.average β γ μ C n : ℂ)) atTop (𝓝 (SK.value β γ)))
    (hb : Tendsto (Ensemble.best μ C) atTop (𝓝 P)) (hδ : 0 < δ) :
    ∀ᶠ D : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Nonempty E] {H : E → Finset V} (_ : uniform H 1)
      (_ : regular H D) (_ : largeGirth H p),
      score H (fun _ => false) (fun _ => false) = (Fintype.card E : ℝ) ∧
      fraction H (fun _ => false) D β γ < 1/2 + (P + δ) / Real.sqrt D := by
  have hc := Ensemble.coefficient_bound β γ μ C hi hv hb
  filter_upwards [eventually_gt_atTop (0:ℕ),ratio_limit β γ hδ] with D hD he
  intro V E _ _ _ _ _ H hu hd hg
  refine ⟨(satisfiable H).1,?_⟩
  have h := (abs_lt.mp (he hu hd hg (fun _ => false))).2
  have hs : 0 < Real.sqrt D := by positivity
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hs]
  linarith only [h,hc]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
