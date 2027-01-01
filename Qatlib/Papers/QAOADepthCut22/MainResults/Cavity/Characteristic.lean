/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.EdgeLimit
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-order response of an ordinary SK edge

Assume a probability law on the reals with mean zero and second
moment one. The characteristic function need not be real. The scale
is the original number of sites, including both marked endpoints.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open MeasureTheory Filter Topology Asymptotics

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The ordinary single-edge expectation. -/
def ordinary (μ : Measure ℝ) (n : ℕ) (x : ℝ) := charFun μ (x / Real.sqrt n)

omit [IsProbabilityMeasure μ] in
/-- A unit second moment supplies the required square integrability. -/
theorem second_moment (h : ∫ y, y^2 ∂μ = 1) : MemLp id 2 μ :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (Integrable.of_integral_ne_zero (show ∫ y, (id y)^2 ∂μ ≠ 0 by simpa only [id_eq,h] using (one_ne_zero : (1:ℝ) ≠ 0)))

/-- The rescaled ordinary edge converges to minus one half the squared phase. -/
theorem ordinary_limit (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (ordinary μ n x - 1)) atTop
      (𝓝 (-(1/2:ℂ) * (x:ℂ)^2)) := by
  by_cases hx : x = 0
  · subst x
    simp [ordinary]
  have ht : Tendsto (fun n : ℕ => x / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he := taylor_charFun_two (P := μ) (X := id) aemeasurable_id h₀ h₁
  rw [Measure.map_id] at he
  have he' : (fun t : ℝ => charFun μ t - (1 - (t:ℂ)^2/2)) =o[𝓝 0]
      fun t => (t:ℂ)^2 := by
    refine he.trans_isBigO (isBigO_of_le _ ?_)
    intro t
    simp only [norm_pow,Complex.norm_real,le_refl]
  have hh := ((he'.tendsto_div_nhds_zero.comp ht).const_mul ((x:ℂ)^2)).sub_const
    ((x:ℂ)^2/2)
  rw [show (x:ℂ)^2 * 0 - (x:ℂ)^2/2 = -(1/2:ℂ)*(x:ℂ)^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let t := x / Real.sqrt n
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hx (by positivity))
  have hs : (n:ℂ) * (t:ℂ)^2 = (x:ℂ)^2 := by
    have hs' : (Real.sqrt n : ℂ)^2 = (n:ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    rw [show (t:ℂ) = (x:ℂ) / Real.sqrt n from Complex.ofReal_div _ _,div_pow,hs']
    have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  change (x:ℂ)^2 * ((charFun μ t - (1 - (t:ℂ)^2/2)) / (t:ℂ)^2) - (x:ℂ)^2/2 =
    (n:ℂ) * (charFun μ t - 1)
  rw [← hs]
  field_simp
  ring

/-- The analytic hypotheses of the complete-graph recurrence for the
actual characteristic function. -/
theorem ordinary_regular {p : ℕ} (γ : Fin p → ℝ)
    (h₀ : ∫ y, y ∂μ = 0) (h₁ : ∫ y, y^2 ∂μ = 1) :
    regular γ (ordinary μ) := by
  exact ⟨fun n => by simp [ordinary],fun n x y => norm_charFun_le_one _,
    fun _ _ => ordinary_limit h₀ h₁ _⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
