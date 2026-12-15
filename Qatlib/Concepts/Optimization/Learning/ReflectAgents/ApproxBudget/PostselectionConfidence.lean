/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.FlagProjection.Born
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Module

/-!
# Joint precision and postselection confidence

The wavefunction error of the entire approximate reflection word
controls both the conditional output law and the success probability.
For independent repetitions from the same initialized state, an
integer logarithmic retry budget bounds the probability of exhausting
the attempts. The finite first-success law uses the same conditional
output law as a single successful attempt.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Qatlib.Concepts.ReflectAgents.ApproxBudget

open Qatlib.Foundations.MatrixGeometry.FlagProjection
open Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance
open Qatlib.Foundations.PureStateMath (BornProb)

/-- Total variation of two real laws on the same finite outcome space. -/
def outcomeTV {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |p a - q a|

/-- An integer budget for independent attempts of success probability at least `p`. -/
def independentRetryCount (p δ : ℝ) : ℕ := ⌈Real.log δ⁻¹ / p⌉₊

/-- The probability of exhausting independent attempts is at most the
requested failure tolerance whenever the per-attempt success floor is positive. -/
theorem independent_retry_failure_le {p q δ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hδ : 0 < δ) : (1 - q) ^ independentRetryCount p δ ≤ δ := by
  have hn : Real.log δ⁻¹ ≤ (independentRetryCount p δ : ℝ) * p := by
    apply (div_le_iff₀ hp).mp
    exact Nat.le_ceil _
  calc
    _ ≤ (1 - p) ^ independentRetryCount p δ :=
      pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hpq 1) _
    _ ≤ (Real.exp (-p)) ^ independentRetryCount p δ :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hpq.trans hq)) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-(independentRetryCount p δ : ℝ) * p) := by
      rw [← Real.exp_nat_mul, mul_neg, neg_mul]
    _ ≤ Real.exp (-Real.log δ⁻¹) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = δ := by rw [Real.log_inv, neg_neg, Real.exp_log hδ]

/-- The mass returned with value `a` by the first success before the cap.
Here `joint a` is the one-attempt probability of success with output `a`. -/
def firstSuccessMass {A : Type*} (n : ℕ) (q : ℝ) (joint : A → ℝ) (a : A) : ℝ :=
  ∑ j ∈ Finset.range n, (1 - q) ^ j * joint a

/-- The first-success joint probability consists of the chance of any
success times the one-attempt conditional output probability. -/
theorem firstSuccessMass_eq {A : Type*} (n : ℕ) {q : ℝ} (hq : 0 < q)
    (joint : A → ℝ) (a : A) :
    firstSuccessMass n q joint a = (1 - (1 - q) ^ n) * (joint a / q) := by
  have hsum := geom_sum_mul_neg (1 - q) n
  rw [sub_sub_cancel] at hsum
  rw [firstSuccessMass, ← Finset.sum_mul, ← hsum]
  field_simp

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem tail_distance_le (S : Finset A) (x y : EuclideanSpace ℂ A)
    (hx : 0 < mass S x) (hy : 0 < mass S y) :
    ‖tail S x - tail S y‖ ≤ 2 * ‖project S x - project S y‖ / Real.sqrt (mass S y) := by
  have hnorm (v : EuclideanSpace ℂ A) : ‖project S v‖ = Real.sqrt (mass S v) := by
    rw [← project_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hx' : ‖tail S x‖ = 1 := by nlinarith [tail_norm_sq S x hx, norm_nonneg (tail S x)]
  have hs := Real.sqrt_pos.mpr hy
  have hscale :
      ((Real.sqrt (mass S y) : ℝ) : ℂ) • (tail S x - tail S y) =
        (project S x - project S y) +
          ((Real.sqrt (mass S y) - Real.sqrt (mass S x) : ℝ) : ℂ) • tail S x := by
    rw [project_source S x hx, project_source S y hy, Complex.ofReal_sub]
    module
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm, ← abs_of_pos hs, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul, hscale]
  apply (norm_add_le _ _).trans
  rw [norm_smul, hx', mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := abs_norm_sub_norm_le (project S y) (project S x)
  rw [norm_sub_rev, hnorm, hnorm] at h
  linarith

private theorem conditional_outcome_tv_le_tail (S : Finset A) (x y : EuclideanSpace ℂ A)
    (hx : 0 < mass S x) (hy : 0 < mass S y) :
    outcomeTV (conditionalBorn S x) (conditionalBorn S y) ≤ ‖tail S x - tail S y‖ := by
  have h₁ : ‖tail S x‖ = 1 := by nlinarith [tail_norm_sq S x hx, norm_nonneg (tail S x)]
  have h₂ : ‖tail S y‖ = 1 := by nlinarith [tail_norm_sq S y hy, norm_nonneg (tail S y)]
  have h := euclidean_basis_born_tv (tail S x) (tail S y) h₁ h₂
  simp only [BornProb, tail_born S x hx, tail_born S y hy] at h
  unfold outcomeTV
  apply h.trans
  apply (Real.sqrt_le_left (norm_nonneg _)).2
  rw [norm_sub_sq (𝕜 := ℂ), h₁, h₂]
  change 1 - ‖inner ℂ (tail S x) (tail S y)‖ ^ 2 ≤
    (1 : ℝ) ^ 2 - 2 * (inner ℂ (tail S x) (tail S y)).re + 1 ^ 2
  nlinarith [Complex.re_le_norm (inner ℂ (tail S x) (tail S y)),
    sq_nonneg (‖inner ℂ (tail S x) (tail S y)‖ - 1)]

/-- A shared error budget controls the flag-amplitude floor, conditional
Born total variation, and the probability of aborting the independent retries. -/
theorem postselected_precision_and_confidence (S : Finset A) (ideal actual : EuclideanSpace ℂ A)
    {η κ δ : ℝ} (hclose : ‖actual - ideal‖ ≤ η) (hκ : κ ≤ Real.sqrt (mass S ideal))
    (hbudget : η < κ) (hactual : mass S actual ≤ 1) (hδ : 0 < δ) :
    (κ - η) ^ 2 ≤ mass S actual ∧
      outcomeTV (conditionalBorn S actual) (conditionalBorn S ideal) ≤ 2 * η / κ ∧
      (1 - mass S actual) ^ independentRetryCount ((κ - η) ^ 2) δ ≤ δ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hclose
  have hκ' : 0 < κ := hη.trans_lt hbudget
  have hproject_norm (v : EuclideanSpace ℂ A) : ‖project S v‖ = Real.sqrt (mass S v) := by
    rw [← project_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hproject : ‖project S actual - project S ideal‖ ≤ η := by
    have hsub : project S (actual - ideal) = project S actual - project S ideal := by
      rw [sub_eq_add_neg, project_add, ← neg_one_smul ℂ ideal,
        project_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [← hsub]
    apply le_trans _ hclose
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [project_norm_sq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hnorm := (abs_norm_sub_norm_le (project S actual) (project S ideal)).trans hproject
  simp only [hproject_norm] at hnorm
  have hamp : κ - η ≤ Real.sqrt (mass S actual) := by
    linarith [(abs_le.mp hnorm).1]
  have hpositive : 0 < mass S actual := Real.sqrt_pos.mp ((sub_pos.mpr hbudget).trans_le hamp)
  have hideal : 0 < mass S ideal := Real.sqrt_pos.mp (hκ'.trans_le hκ)
  have hp : (κ - η) ^ 2 ≤ mass S actual := by
    simpa only [Real.sq_sqrt hpositive.le] using
      (pow_le_pow_left₀ (sub_nonneg.mpr hbudget.le) hamp 2)
  refine ⟨hp, ?_, independent_retry_failure_le (by positivity) hp hactual hδ⟩
  calc
    _ ≤ ‖tail S actual - tail S ideal‖ := conditional_outcome_tv_le_tail S actual ideal hpositive hideal
    _ ≤ 2 * ‖project S actual - project S ideal‖ / Real.sqrt (mass S ideal) :=
      tail_distance_le S actual ideal hpositive hideal
    _ ≤ 2 * η / Real.sqrt (mass S ideal) := by gcongr
    _ ≤ 2 * η / κ := div_le_div_of_nonneg_left (by positivity) hκ' hκ

/-- Apply the joint normalization and confidence budget directly to the
executed reflection word with initialized ancillas. The one-call error
needed here is only at the checked ideal inputs. -/
theorem reflecting_word_postselection_budget {X : Type*} [Fintype X]
    (v : EuclideanSpace ℂ X) (idealRound : EuclideanSpace ℂ X →ₗᵢ[ℂ] EuclideanSpace ℂ X)
    (embed : EuclideanSpace ℂ X →ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (check approx : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (accept : Finset A) (n : ℕ) (ε κ δ : ℝ)
    (hcall : ∀ j < n,
      ‖(approx.comp check) (embed ((idealRound^[j]) v)) - embed ((idealRound^[j + 1]) v)‖ ≤ ε)
    (hκ : κ ≤ Real.sqrt (mass accept (embed ((idealRound^[n]) v))))
    (hbudget : (n : ℝ) * ε < κ)
    (hnorm : mass accept (((approx.comp check)^[n]) (embed v)) ≤ 1)
    (hδ : 0 < δ) :
    let actual := ((approx.comp check)^[n]) (embed v)
    let ideal := embed ((idealRound^[n]) v)
    (κ - (n : ℝ) * ε) ^ 2 ≤ mass accept actual ∧
      outcomeTV (conditionalBorn accept actual) (conditionalBorn accept ideal) ≤
        2 * ((n : ℝ) * ε) / κ ∧
      (1 - mass accept actual) ^
        independentRetryCount ((κ - (n : ℝ) * ε) ^ 2) δ ≤ δ := by
  let step := approx.comp check
  have hrun : ∀ j ≤ n, ‖(step^[j]) (embed v) - embed ((idealRound^[j]) v)‖ ≤ (j : ℝ) * ε := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      let x := (step^[j]) (embed v)
      let y := embed ((idealRound^[j]) v)
      let z := embed ((idealRound^[j + 1]) v)
      rw [Function.iterate_succ_apply']
      change ‖step x - z‖ ≤ _
      calc
        _ ≤ ‖step x - step y‖ + ‖step y - z‖ := by
          rw [← sub_add_sub_cancel (step x) (step y) z]
          exact norm_add_le _ _
        _ = ‖x - y‖ + ‖step y - z‖ := by rw [← map_sub, LinearIsometry.norm_map]
        _ ≤ (j : ℝ) * ε + ε := add_le_add (ih (by omega)) (hcall j (by omega))
        _ = _ := by push_cast; ring
  exact postselected_precision_and_confidence accept _ _ (hrun n le_rfl) hκ hbudget hnorm hδ

end Qatlib.Concepts.ReflectAgents.ApproxBudget
