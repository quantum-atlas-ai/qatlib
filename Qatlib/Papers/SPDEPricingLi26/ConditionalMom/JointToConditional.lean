/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Joint-to-conditional moment transfer

This is the measure-theoretic estimate in [SPDEPricingLi26], Lemma 2 of
[arXiv:2606.31076v1](https://arxiv.org/abs/2606.31076v1).
The moment observable can already include the maximum over a finite time grid.
Conditioning is represented by a sub-sigma-algebra of the joint probability space.
The estimate gives a path-dependent constant and retains the polynomial loss in level.
-/

public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory

namespace Qatlib.Papers.SPDEPricingLi26.ConditionalMom

/-- A uniform bound on joint moments at positive scales gives, almost surely, a single
finite constant controlling all conditional moments at the same scales with a polynomial
loss of any exponent greater than one. Taking the scales to be dyadic powers and the
observables to be grid maxima of powers gives the estimate of Lemma 2. -/
theorem conditional_moment_le_polynomial_loss {Ω : Type*}
    {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (moment : ℕ → Ω → ℝ) (scale : ℕ → ℝ) (C a : ℝ)
    (ha : 1 < a) (hC : 0 ≤ C) (hscale : ∀ n, 0 < scale n)
    (hint : ∀ n, Integrable (moment n) μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] moment n)
    (hjoint : ∀ n, ∫ ω, moment n ω ∂μ ≤ C * scale n) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      μ[moment n | m] ω ≤ K * ((n : ℝ) + 1) ^ a * scale n := by
  let weight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ a
  have hw (n : ℕ) : 0 < weight n := Real.rpow_pos_of_pos (by positivity) _
  have hs : Summable (fun n => C / weight n) := by
    have hbase := Real.summable_nat_rpow.mpr (show -a < -1 by linarith)
    have hshift := (summable_nat_add_iff 1).2 hbase
    have hinv : Summable (fun n => (weight n)⁻¹) := hshift.congr fun n => by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity) a]
    simpa only [div_eq_mul_inv] using hinv.mul_left C
  let normalized (n : ℕ) (ω : Ω) : ℝ :=
    μ[moment n | m] ω / (weight n * scale n)
  have hi (n : ℕ) : Integrable (normalized n) μ :=
    integrable_condExp.div_const _
  have hn (n : ℕ) : 0 ≤ᵐ[μ] normalized n := by
    filter_upwards [condExp_nonneg (m := m) (hnonneg n)] with ω hω
    exact div_nonneg hω (mul_nonneg (hw n).le (hscale n).le)
  have hb (n : ℕ) : ∫ ω, normalized n ω ∂μ ≤ C / weight n := by
    have hd := mul_pos (hw n) (hscale n)
    have hmean : (∫ ω, μ[moment n | m] ω ∂μ) = ∫ ω, moment n ω ∂μ := by
      simpa only [setIntegral_univ] using
        setIntegral_condExp (m₀ := m₀) (m := m) (μ := μ) hm (hint n) MeasurableSet.univ
    rw [show normalized n = fun ω => μ[moment n | m] ω / (weight n * scale n) by rfl,
      integral_div, hmean, div_le_iff₀ hd]
    calc
      _ ≤ C * scale n := hjoint n
      _ = C / weight n * (weight n * scale n) := by
        field_simp [(hw n).ne']
  let total (ω : Ω) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (normalized n ω)
  have ht : (∫⁻ ω, total ω ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ ω, total ω ∂μ) = ∑' n, ENNReal.ofReal (∫ ω, normalized n ω ∂μ) := by
        rw [show (fun ω => total ω) = _ by rfl,
          lintegral_tsum (fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
        exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm
      _ ≤ ∑' n, ENNReal.ofReal (C / weight n) :=
        ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hb n)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg hC (hw n).le) hs]
        exact ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable[m₀] total μ := by
    let _ : MeasurableSpace Ω := m₀
    exact AEMeasurable.tsum fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [ae_lt_top' hmeas ht] with ω hω
  refine ⟨(total ω).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  have hterm : ENNReal.ofReal (normalized n ω) ≤ total ω :=
    ENNReal.le_tsum (f := fun k => ENNReal.ofReal (normalized k ω)) n
  have hreal := ENNReal.toReal_mono hω.ne hterm
  rw [ENNReal.toReal_ofReal'] at hreal
  have hquot : normalized n ω ≤ (total ω).toReal := (le_max_left _ _).trans hreal
  unfold normalized at hquot
  simpa [mul_assoc, weight] using (div_le_iff₀ (mul_pos (hw n) (hscale n))).mp hquot

/-- The price error at level `n` and the coupled correction from level `n` to
`n+1` have conditional second moments bounded by one path-dependent constant
times `(n+1)^a 4⁻ⁿ`. The joint inputs are level-wise strong error moments.
The correction uses both payoffs on the same sample space, as in the proof of
[SPDEPricingLi26], Theorem 3. -/
theorem conditional_price_and_correction_moments_le {Ω : Type*}
    {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (price : Ω → ℝ) (P : ℕ → Ω → ℝ) (C a : ℝ)
    (ha : 1 < a) (hC : 0 ≤ C)
    (hP : ∀ n, AEStronglyMeasurable[m₀] (P n) μ)
    (hint : ∀ n, Integrable (fun ω => (P n ω - price ω) ^ 2) μ)
    (hjoint : ∀ n, (∫ ω, (P n ω - price ω) ^ 2 ∂μ) ≤ C * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      μ[fun ω' => (P n ω' - price ω') ^ 2 | m] ω ≤ K * ((n : ℝ) + 1) ^ a * (1 / 4) ^ n ∧
      μ[fun ω' => (P (n + 1) ω' - P n ω') ^ 2 | m] ω ≤
        K * ((n : ℝ) + 1) ^ a * (1 / 4) ^ n := by
  let err (n : ℕ) (ω : Ω) := (P n ω - price ω) ^ 2
  let correction (n : ℕ) (ω : Ω) := (P (n + 1) ω - P n ω) ^ 2
  let majorant (n : ℕ) (ω : Ω) := 2 * (err n ω + err (n + 1) ω)
  have hmajor (n : ℕ) : Integrable (majorant n) μ :=
    ((hint n).add (hint (n + 1))).const_mul 2
  have hmajorJoint (n : ℕ) : (∫ ω, majorant n ω ∂μ) ≤ (3 * C) * (1 / 4 : ℝ) ^ n := by
    dsimp [majorant]
    rw [integral_const_mul, integral_add (hint n) (hint (n + 1))]
    have hnext := hjoint (n + 1)
    rw [pow_succ] at hnext
    have hpos : 0 ≤ C * (1 / 4 : ℝ) ^ n := by positivity
    linarith [hjoint n]
  have hnonneg (n : ℕ) : 0 ≤ᵐ[μ] majorant n :=
    Eventually.of_forall fun ω => by dsimp [majorant, err]; positivity
  have hpoint (n : ℕ) (ω : Ω) : correction n ω ≤ majorant n ω := by
    dsimp [correction, majorant, err]
    nlinarith [sq_nonneg (P n ω + P (n + 1) ω - 2 * price ω)]
  have hmeas (n : ℕ) : AEStronglyMeasurable[m₀] (correction n) μ := by
    exact ((hP (n + 1)).sub (hP n)).pow 2
  have hci (n : ℕ) : Integrable (correction n) μ :=
    (hmajor n).mono' (hmeas n) <| Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint n ω
  have he (n : ℕ) : μ[err n | m] ≤ᵐ[μ] μ[majorant n | m] :=
    condExp_mono (hint n) (hmajor n) (Eventually.of_forall fun ω => by
      dsimp [err, majorant]; nlinarith [sq_nonneg (P n ω - price ω),
        sq_nonneg (P (n + 1) ω - price ω)])
  have hc (n : ℕ) : μ[correction n | m] ≤ᵐ[μ] μ[majorant n | m] :=
    condExp_mono (hci n) (hmajor n) (Eventually.of_forall (hpoint n))
  filter_upwards [conditional_moment_le_polynomial_loss hm μ majorant
    (fun n => (1 / 4 : ℝ) ^ n) (3 * C) a ha (by positivity) (fun _ => by positivity)
    hmajor hnonneg hmajorJoint, ae_all_iff.mpr he, ae_all_iff.mpr hc] with ω hω hωe hωc
  obtain ⟨K, hK, hbound⟩ := hω
  exact ⟨K, hK, fun n => ⟨(hωe n).trans (hbound n), (hωc n).trans (hbound n)⟩⟩

end Qatlib.Papers.SPDEPricingLi26.ConditionalMom
