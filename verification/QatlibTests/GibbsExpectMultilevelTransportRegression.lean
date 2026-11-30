/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GibbsExpect26.MeanEstimation.FiniteMultilevel
import Qatlib.Papers.GibbsExpect26.TailTransform.GibbsTransport

/-!
# Finite multilevel estimation and Gibbs transport regression

Two levels share the same nonconstant two-point noise and retain a nonzero
truncation bias. The transport checks use distinct finite laws and a dilation
with nonunit Jacobian.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory InformationTheory Finset
open Qatlib.Papers.GibbsExpect26.MeanEstimation
open Qatlib.Papers.GibbsExpect26.TailTransform

namespace QatlibTests.GibbsExpectMultilevelTransportRegression

private noncomputable def coin (a b : NNReal) : Measure Bool :=
  a • Measure.dirac false + b • Measure.dirac true

local instance : IsProbabilityMeasure (coin (1 / 2) (1 / 2)) := by
  constructor
  rw [coin, Measure.add_apply]
  norm_num [Measure.smul_apply]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- A fair two-point law integrates by averaging the two values. -/
private theorem integral_coin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    (∫ b, g b ∂coin (1 / 2) (1 / 2)) = (1 / 2 : ℝ) • (g false + g true) := by
  dsimp [coin]
  rw [integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
    (integrable_dirac (by simp)).smul_measure_nnreal]
  norm_num [integral_smul_nnreal_measure, integral_dirac, smul_add, NNReal.smul_def]

private noncomputable def direction : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (3 / 5 : ℝ) else 4 / 5)

/-- The chosen Euclidean direction has unit norm. -/
private theorem direction_norm : ‖direction‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [direction]

private noncomputable def levelEstimate (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then (2 : ℝ) • direction else 0

example : (∫ b, ‖(∑ _i ∈ range 2, levelEstimate b) - (3 : ℝ) • direction‖ ^ 2
    ∂coin (1 / 2) (1 / 2)) ≤ 5 := by
  let m (i : ℕ) := (i : ℝ) • direction
  have htel (i : ℕ) : m (i + 1) - m i = direction := by
    simp [m, ← sub_smul, Nat.cast_succ]
  have hmem : MemLp levelEstimate 2 (coin (1 / 2) (1 / 2)) := MemLp.of_discrete
  have hmean : (∫ b, levelEstimate b ∂coin (1 / 2) (1 / 2)) = direction := by
    rw [integral_coin]
    norm_num [levelEstimate, smul_smul]
  have hvar : (∫ b, ‖levelEstimate b - direction‖ ^ 2 ∂coin (1 / 2) (1 / 2)) = 1 := by
    rw [integral_coin]
    have h : (2 : ℝ) • direction - direction = direction := by
      rw [two_smul, add_sub_cancel_right]
    norm_num [levelEstimate, h, direction_norm]
  have hresult := multilevel_mse_le 2 (fun _ => levelEstimate) m ((3 : ℝ) • direction)
    (fun _ => 1) (fun _ _ => hmem) (fun i _ => (htel i).symm ▸ hmean) (by simp [m])
    (fun _ _ => zero_le_one) (fun i _ => by simpa only [htel, hvar, one_pow] using le_refl (1 : ℝ))
  convert hresult using 1
  norm_num [m, ← sub_smul, norm_smul, direction_norm, sum_range_succ]

private noncomputable def geometricCost (i : ℕ) (σ : ℝ) : ℝ :=
  2 * ((1 / 2 : ℝ) ^ i) ^ 2 / σ

example : ∃ σ : ℕ → ℝ, (∀ i, 0 < σ i) ∧ (∑ i ∈ range 2, σ i) = 1 ∧
    (∑ i ∈ range 2, geometricCost i (σ i)) ≤ 9 / 2 := by
  convert exists_geometric_allocation 2 (by decide) (A := 2) (q := 1 / 2) (τ := 1)
    (by norm_num) (by norm_num) geometricCost (fun _ _ _ _ => le_rfl) using 1
  norm_num [sum_range_succ]

example : ∃ σ : ℕ → ℝ, (∀ i, 0 < σ i) ∧ (∑ i ∈ range 2, σ i) = 1 ∧
    (∑ i ∈ range 2, geometricCost i (σ i)) ≤ 8 := by
  convert exists_uniform_cost_allocation (A := 2) (q := 1 / 2) (τ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    geometricCost (fun _ _ _ => le_rfl) 2 (by decide) using 1
  norm_num

private def flip : Bool ≃ᵐ Bool where
  toEquiv := ⟨Bool.not, Bool.not, by decide, by decide⟩
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

example : klDiv ((coin (1 / 4) (3 / 4)).map flip.symm) ((coin (1 / 2) (1 / 2)).map flip.symm) =
    klDiv (coin (1 / 4) (3 / 4)) (coin (1 / 2) (1 / 2)) := by
  let _ : IsFiniteMeasure (coin (1 / 4) (3 / 4)) := by unfold coin; infer_instance
  exact klDiv_map_symm_eq flip _ _

private noncomputable def dilation : ℝ ≃ ℝ := Equiv.mulLeft₀ 2 (by norm_num)

example :
    let f := fun x : ℝ => x ^ 2
    let fh := fun x : ℝ => (dilation x) ^ 2 - Real.log (2 : ℝ)
    (∫ x, Real.exp (-fh x)) = (∫ x, Real.exp (-f x)) ∧
      (∫ x, Real.exp (-fh x) * (dilation x) ^ 2) / (∫ x, Real.exp (-fh x)) =
        (∫ x, Real.exp (-f x) * x ^ 2) / (∫ x, Real.exp (-f x)) := by
  let D : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hd (x : ℝ) : HasFDerivAt dilation D x := by
    exact D.hasFDerivAt
  have hdet : D.det = 2 := by
    change ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = 2
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  simpa only [hdet] using gibbs_expectation_change_variables volume dilation (fun _ => D)
    hd (fun _ => by rw [hdet]; norm_num) (fun x => x ^ 2) (fun x => x ^ 2)

end QatlibTests.GibbsExpectMultilevelTransportRegression
