/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SPDEPricingLi26.PayoffError.StrongPayoff
import Qatlib.Papers.SPDEPricingLi26.ConditionalMom.JointToConditional
import Qatlib.Papers.SPDEPricingLi26.ClippedEstimate.NestedError
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.UniformOn

/-! Ordinary-module tests for grid pricing, conditional moments, and clipping with failure. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory
open Qatlib.Papers.SPDEPricingLi26

set_option warningAsError true

namespace QatlibTests.SPDEPricingStrongError

/-- The fair two-point law used for the conditional-moment and clipping tests. -/
private noncomputable def coin : Measure Bool := uniformOn Set.univ

private noncomputable instance : IsProbabilityMeasure coin :=
  inferInstanceAs (IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)))

/-- A constant random variable has its actual norm as its Lᵖ norm under this law. -/
private theorem constant_lp_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) (x : E) (r : ℝ≥0) (hx : ‖x‖ ≤ r) :
    eLpNorm (fun _ : Bool => x) p coin ≤ r := by
  rw [eLpNorm_const' _ hp hp', measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_nnnorm]
  exact ENNReal.coe_le_coe.mpr hx

example :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g (x : EuclideanSpace ℝ (Fin 2)) := x 0
    eLpNorm (fun _ : Bool =>
        PayoffError.gridPayoff g (fun _ : Fin 2 => v) (fun _ => 3) (fun _ => 1) -
        PayoffError.gridPayoff g (fun _ : Fin 2 => w) (fun _ => 2) (fun _ => 0)) 2 coin ≤ 5 := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g (x : EuclideanSpace ℝ (Fin 2)) := x 0
  have hg : LipschitzWith 1 g :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using PiLp.dist_apply_le x y 0
  have hcoord : g v = 2 := by simp [g, v]
  have hstate : ‖v - w‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 2 => ℝ) 2 0 2 - PiLp.single 2 0 1‖ = 1
    rw [← PiLp.single_sub, PiLp.norm_single]
    norm_num
  have bound := PayoffError.strong_grid_payoff_error_le coin (fun _ => 1) g 1 hg
    (fun _ _ _ => v) (fun _ _ _ => w)
    (fun _ _ _ => 3) (fun _ _ _ => 2) (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0)
    2 1 1 1 0 (fun _ => 1)
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    (fun _ => constant_lp_le (by norm_num) (by norm_num) (fun _ : Fin 2 => g v) 2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => by norm_num [hcoord]))
    (fun _ => constant_lp_le (by norm_num) (by norm_num) (fun _ : Fin 2 => (2 : ℝ)) 2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => by norm_num))
    (fun _ => by
      simpa only [Pi.sub_def, ENNReal.coe_one, mul_one] using
        constant_lp_le (p := 4) (by norm_num) (by norm_num)
        (fun _ : Fin 2 => v - w) 1
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => by simp [hstate]))
    (fun _ => by
      simpa only [Pi.sub_def, ENNReal.coe_one, mul_one] using
        constant_lp_le (p := 4) (by norm_num) (by norm_num)
        (fun _ : Fin 2 => (3 : ℝ) - 2) 1
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => by norm_num))
    (fun _ => by
      simpa only [Pi.sub_def, ENNReal.coe_one, mul_one] using
        constant_lp_le (p := 2) (by norm_num) (by norm_num)
        (fun _ : Fin 2 => (1 : ℝ) - 0) 1
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => by norm_num))
    (fun _ => by simp) 0
  exact bound.trans (by norm_num)

example :
    ∀ᵐ ω ∂coin, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      coin[(fun _ => (1 / 4 : ℝ) ^ n) | ⊥] ω ≤ K * ((n : ℝ) + 1) ^ (2 : ℝ) * (1 / 4) ^ n := by
  apply ConditionalMom.conditional_moment_le_polynomial_loss bot_le coin
    (fun n _ => (1 / 4 : ℝ) ^ n) (fun n => (1 / 4 : ℝ) ^ n) 1 2
    (by norm_num) (by norm_num) (fun _ => by positivity) (fun _ => integrable_const _)
  · exact fun _ => Eventually.of_forall fun _ => by positivity
  · intro n
    simp

/-- Price levels with nonzero bias and nonzero coarse-to-fine corrections. -/
private noncomputable def priceLevel (n : ℕ) (_ : Bool) : ℝ := 3 + (1 / 2 : ℝ) ^ n

example :
    ∀ᵐ ω ∂coin, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      coin[(fun b => (priceLevel n b - 3) ^ 2) | ⊥] ω ≤
        K * ((n : ℝ) + 1) ^ (2 : ℝ) * (1 / 4) ^ n ∧
      coin[(fun b => (priceLevel (n + 1) b - priceLevel n b) ^ 2) | ⊥] ω ≤
        K * ((n : ℝ) + 1) ^ (2 : ℝ) * (1 / 4) ^ n := by
  apply ConditionalMom.conditional_price_and_correction_moments_le bot_le coin
    (fun _ => 3) priceLevel 1 2 (by norm_num) (by norm_num)
    (fun _ => aestronglyMeasurable_const) (fun n => by
      change Integrable (fun _ : Bool => ((3 + (1 / 2 : ℝ) ^ n) - 3) ^ 2) coin
      exact integrable_const _)
  intro n
  have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  have hdiff : (3 : ℝ) + (1 / 2 : ℝ) ^ n - 3 = (1 / 2 : ℝ) ^ n := by ring
  change (∫ _ : Bool, ((3 + (1 / 2 : ℝ) ^ n) - 3) ^ 2 ∂coin) ≤ 1 * (1 / 4) ^ n
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    hdiff, hpow, one_mul]

example :
    (∫ b, (ClippedEstimate.clipPrice 2 (if b then (2 : ℝ) else -5) - 1) ^ 2 ∂coin) ≤ 9 := by
  have hh : coin ({false} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
    rw [coin, uniformOn_univ]
    simp
  have bound := ClippedEstimate.clipped_price_mean_square_le coin 2 (by norm_num)
    (fun _ => 1) (fun _ (b : Bool) => if b then 2 else -5)
    (fun _ => {true}) (fun _ => 1)
    measurable_const (fun _ => Measurable.of_discrete)
    (Eventually.of_forall fun _ => by norm_num)
    (fun _ => measurableSet_singleton _) (fun _ => by norm_num)
    (fun _ => Eventually.of_forall fun b hb => by
      have hb' : b = true := hb
      subst b
      norm_num) 0
  have hcomplement : ({true} : Set Bool)ᶜ = {false} := by
    ext b
    cases b <;> simp
  rw [hcomplement, hh] at bound
  exact bound.trans (by norm_num)

end QatlibTests.SPDEPricingStrongError
