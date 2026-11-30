/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
public import Qatlib.Papers.QFinanceMC18.GbmDefs

@[expose] public section

/-!
# Discounted geometric Brownian stock paths

[RebentrostGuptBromley2018], Lemma 2, uses the martingale property of the
discounted stock on a risk-neutral Brownian path. We prove this property
for the natural filtration using the Gaussian law of each future
increment and its independence from the history.

## References

* [Rebentrost, Gupt, and Bromley, 2018][RebentrostGuptBromley2018]
-/

namespace Qatlib.Papers.QFinanceMC18

open MeasureTheory ProbabilityTheory
open Qatlib.Papers.QFinanceMC18.GbmDefs
open Qatlib.Foundations.StochasticCalc.LognormalPay
open scoped NNReal ProbabilityTheory

/-- The discounted stock along a path, with the deterministic rate canceled. -/
noncomputable def discountedStockPath {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (S₀ σ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ * Real.exp (σ * B t ω - (t : ℝ) * σ ^ 2 / 2)

/-- The path value equals the terminal stock formula evaluated at that time and
discounted with the risk-free rate. -/
theorem discounted_stock_path_eq {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (S₀ r σ : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    discountedStockPath B S₀ σ t ω = Real.exp (-(r * t)) * stock S₀ r σ t (B t ω) := by
  unfold discountedStockPath stock terminalLevel
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The compensating drift makes a centered Gaussian exponential integrable with mean one. -/
private theorem gaussian_exponential_unit_mean {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (σ : ℝ) :
    Integrable (fun ω => Real.exp (σ * X ω - (v : ℝ) * σ ^ 2 / 2)) μ ∧
      (∫ ω, Real.exp (σ * X ω - (v : ℝ) * σ ^ 2 / 2) ∂μ) = 1 := by
  have hm : mgf X μ σ = Real.exp ((v : ℝ) * σ ^ 2 / 2) := by
    simpa only [zero_mul, zero_add] using mgf_gaussianReal hX σ
  have hi : Integrable (fun ω => Real.exp (σ * X ω)) μ := by
    apply mgf_pos_iff.mp
    rw [hm]
    exact Real.exp_pos _
  have hsplit : (fun ω => Real.exp (σ * X ω - (v : ℝ) * σ ^ 2 / 2)) =
      fun ω => Real.exp (σ * X ω) * Real.exp (-((v : ℝ) * σ ^ 2 / 2)) := by
    funext ω
    rw [sub_eq_add_neg, Real.exp_add]
  constructor
  · rw [hsplit]
    exact hi.mul_const _
  · rw [hsplit, integral_mul_const]
    change mgf X μ σ * Real.exp (-((v : ℝ) * σ ^ 2 / 2)) = 1
    rw [hm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The discounted stock is integrable at every time of a pre-Brownian path. -/
theorem discounted_stock_path_integrable {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (S₀ σ : ℝ) (t : ℝ≥0) :
    Integrable (discountedStockPath B S₀ σ t) μ :=
  (gaussian_exponential_unit_mean (hB.hasLaw_eval t) σ).1.const_mul S₀

/-- The discounted exponential stock in [RebentrostGuptBromley2018], Lemma 2,
is a martingale for the natural filtration of a strongly measurable Brownian
process. This covers all pairs of nonnegative times. -/
theorem discounted_stock_path_martingale {Ω : Type} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hMeas : ∀ t, StronglyMeasurable (B t))
    (S₀ σ : ℝ) :
    Martingale (discountedStockPath B S₀ σ) (Filtration.natural B hMeas) μ := by
  let ℱ := Filtration.natural B hMeas
  have hAd : StronglyAdapted ℱ (discountedStockPath B S₀ σ) := by
    intro t
    have hcont : Continuous (fun x : ℝ => S₀ * Real.exp (σ * x - (t : ℝ) * σ ^ 2 / 2)) := by
      fun_prop
    exact hcont.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural hMeas t)
  refine ⟨hAd, fun s t hst => ?_⟩
  let X : Ω → ℝ := fun ω => B t ω - B s ω
  let e : Ω → ℝ := fun ω => Real.exp (σ * X ω - ((t - s : ℝ≥0) : ℝ) * σ ^ 2 / 2)
  have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)),
      NNReal.coe_sub hst]
  have hLaw : HasLaw X (gaussianReal 0 (t - s)) μ := by
    rw [← hdist]
    exact hB.hasLaw_sub t s
  obtain ⟨heInt, heMean⟩ := gaussian_exponential_unit_mean hLaw σ
  let mX := MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)
  have hXm : Measurable[mΩ] X := (hMeas t).measurable.sub (hMeas s).measurable
  have hmX : mX ≤ mΩ := hXm.comap_le
  have heMeas : StronglyMeasurable[mX] e := by
    have hcont : Continuous (fun x : ℝ =>
      Real.exp (σ * x - ((t - s : ℝ≥0) : ℝ) * σ ^ 2 / 2)) := by fun_prop
    have hOwn : Measurable[mX] X := measurable_iff_comap_le.mpr le_rfl
    exact hcont.comp_stronglyMeasurable hOwn.stronglyMeasurable
  have hi₀ := (hB.indepFun_shift s).comp (measurable_pi_apply (t - s)) measurable_id
  have hi₁ : IndepFun X (fun ω (u : Set.Iic s) => B u ω) μ := by
    simpa [X, Function.comp_def, add_tsub_cancel_of_le hst] using hi₀
  have hi : Indep mX (ℱ s) μ := by
    change Indep mX (Filtration.natural B hMeas s) μ
    rw [Filtration.natural_eq_comap]
    exact hi₁
  have hcond := condExp_indep_eq (μ := μ) hmX (ℱ.le s) heMeas hi
  have hmul : discountedStockPath B S₀ σ t = discountedStockPath B S₀ σ s * e := by
    funext ω
    unfold discountedStockPath e X
    change S₀ * Real.exp (σ * B t ω - (t : ℝ) * σ ^ 2 / 2) =
      (S₀ * Real.exp (σ * B s ω - (s : ℝ) * σ ^ 2 / 2)) *
        Real.exp (σ * (B t ω - B s ω) - ((t - s : ℝ≥0) : ℝ) * σ ^ 2 / 2)
    rw [mul_assoc, ← Real.exp_add, NNReal.coe_sub hst]
    congr 2
    ring
  have hprod : Integrable (discountedStockPath B S₀ σ s * e) μ := by
    rw [← hmul]
    exact @discounted_stock_path_integrable Ω mΩ μ _ B hB S₀ σ t
  change μ[discountedStockPath B S₀ σ t | ℱ s] =ᵐ[μ] discountedStockPath B S₀ σ s
  rw [hmul]
  apply (condExp_mul_of_stronglyMeasurable_left (hAd s) hprod heInt).trans
  filter_upwards [hcond] with ω hω
  change discountedStockPath B S₀ σ s ω * μ[e | ℱ s] ω = discountedStockPath B S₀ σ s ω
  rw [hω]
  change discountedStockPath B S₀ σ s ω * (∫ ω, e ω ∂μ) = discountedStockPath B S₀ σ s ω
  rw [show (∫ ω, e ω ∂μ) = 1 from heMean, mul_one]

/-- Evaluating the Black–Scholes stock formula along the Brownian path and
discounting at the stated rate gives the risk-neutral martingale. -/
theorem discounted_gbm_stock_martingale {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hMeas : ∀ t, StronglyMeasurable (B t)) (S₀ r σ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (-(r * (t : ℝ))) * stock S₀ r σ t (B t ω))
      (Filtration.natural B hMeas) μ := by
  have he : (fun (t : ℝ≥0) ω => Real.exp (-(r * (t : ℝ))) * stock S₀ r σ t (B t ω)) =
      discountedStockPath B S₀ σ := funext fun t => funext fun ω =>
    (discounted_stock_path_eq B S₀ r σ t ω).symm
  rw [he]
  exact discounted_stock_path_martingale hB hMeas S₀ σ

end Qatlib.Papers.QFinanceMC18
