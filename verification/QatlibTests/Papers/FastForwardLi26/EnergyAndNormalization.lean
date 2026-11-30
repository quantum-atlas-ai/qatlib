/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FastForwardLi26.CarlemanEmbed.EnergyEstimates
import Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormalizedError
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-! # Consumer checks for Carleman energy and normalization estimates

The examples use a nonconstant forced quadratic trajectory, a nonzero
truncation defect, and pairs of distinct nonzero reference and trial vectors.
-/

set_option autoImplicit false

namespace QatlibTests.Papers.FastForwardLi26

open Set
open scoped InnerProductSpace
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.SourceModel
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.EnergyEstimates
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormalizedError

/-- Positive quadratic and forcing bounds with a smaller rescaling root of one half. -/
private noncomputable def params : CarlemanParams := ⟨1, 3, 1, 1, 2 / 3, 1 / 2⟩

/-- The chosen parameters obey the weak-nonlinearity and rescaling conditions. -/
private theorem params_valid : params.Valid := by
  constructor <;> norm_num [params]

/-- A solution with value one initially and value one half at the final time. -/
private noncomputable def trajectory (s : ℝ) : ℂ := ((1 - s : ℝ) : ℂ)

/-- The time-dependent forcing for the trajectory with linear coefficient minus three. -/
private noncomputable def forcing (s : ℝ) : ℂ :=
  ((-1 + 3 * (1 - s) - (1 - s) ^ 2 : ℝ) : ℂ)

/-- The nonlinear barrier applies on a positive time interval with nonzero forcing. -/
example :
    ‖(params.γ : ℂ) • trajectory (1 / 2)‖ ≤ ‖(params.γ : ℂ) • trajectory 0‖ ∧
      ‖(params.γ : ℂ) • trajectory 0‖ ≤ 2 * params.R / (1 + params.R) := by
  refine quadratic_solution_norm_barrier params params_valid
    (fun _ => (-3 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (fun _ => ContinuousLinearMap.mul ℂ ℂ) forcing trajectory
    (T := 1 / 2) (by norm_num [trajectory, params]) (by unfold trajectory; fun_prop)
    ?_ ?_ (fun _ _ => ContinuousLinearMap.opNorm_mul_le ℂ ℂ) ?_ (1 / 2) (by norm_num [mem_Icc])
  · intro s _
    have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp
    have heval : ((-3 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (trajectory s) +
        ContinuousLinearMap.mul ℂ ℂ (trajectory s) (trajectory s) + forcing s = -1 := by
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, trajectory, forcing]
      push_cast
      ring
    rw [heval]
    unfold trajectory
    simpa only [Pi.sub_apply, id_eq, zero_sub, Complex.ofReal_neg, Complex.ofReal_one] using h
  · intro _ _ v
    change (⟪v, (-3 : ℂ) • v⟫_ℂ).re ≤ -params.b * ‖v‖ ^ 2
    rw [inner_smul_right, Complex.mul_re]
    have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [hv]
    norm_num [params]
  · intro s hs
    have hs₀ : 0 ≤ s := hs.1
    have hs₁ : s ≤ 1 / 2 := hs.2.le
    rw [forcing, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> dsimp [params] <;>
      nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]

/-- A nonzero defect produces linearly growing error on the test interval. -/
private noncomputable def error (s : ℝ) : ℂ := ((s / 4 : ℝ) : ℂ)

/-- The forced error equation has a linear coefficient of minus one. -/
private noncomputable def generator (_ : ℝ) : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ

/-- The forcing needed for the chosen error trajectory. -/
private noncomputable def defect (s : ℝ) : ℂ := (((1 + s) / 4 : ℝ) : ℂ)

/-- The nonconstant error solves the forced differential equation. -/
private theorem error_derivative (s : ℝ) :
    HasDerivAt error (generator s (error s) + defect s) s := by
  have heval : generator s (error s) + defect s = ((1 / 4 : ℝ) : ℂ) := by
    simp only [generator, neg_apply, ContinuousLinearMap.id_apply, error, defect]
    push_cast
    ring
  rw [heval]
  exact ((hasDerivAt_id s).div_const (4 : ℝ)).ofReal_comp

/-- The witness generator has dissipativity rate one. -/
private theorem generator_energy (s : ℝ) (v : ℂ) :
    (⟪v, generator s v⟫_ℂ).re = -‖v‖ ^ 2 := by
  rw [generator, neg_apply, ContinuousLinearMap.id_apply,
    inner_neg_right, Complex.neg_re]
  congr 1
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

/-- The scalar homogeneous propagator has the spectral bound at positive time. -/
example :
    ‖((Real.exp (-1) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ Real.exp (-1) := by
  let U : ℝ → ℂ →L[ℂ] ℂ := fun s => (Real.exp (-s) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have h := propagator_opNorm_le generator U (d := 1) (s := 0) (T := 1)
    (by simp [U]) (fun v => by dsimp [U]; fun_prop) (by
      intro s _ v
      have hv := (((hasDerivAt_id s).neg.exp).ofReal_comp).smul_const v
      simpa [U, generator] using hv)
    (fun s _ v => by simp only [generator_energy, neg_one_mul, le_refl])
    1 (by norm_num [mem_Icc])
  simpa [U] using h

/-- The witness defect has norm at most one half on the unit time interval. -/
private theorem defect_norm (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖defect s‖ ≤ 1 / 2 := by
  have hs₀ : 0 ≤ s := hs.1
  have hs₁ : s < 1 := hs.2
  rw [defect, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- The forced norm bound applies to nonzero error at positive time. -/
example : ‖error 1‖ ≤ 1 / 2 := by
  have h := forced_solution_norm_le generator defect error
    (d := 1) (M := 1 / 2) (s := 0) (T := 1)
    (by norm_num) (by norm_num) (by norm_num [error]) (by unfold error; fun_prop)
    (fun s _ => error_derivative s)
    (fun s _ v => by simp only [generator_energy, neg_one_mul, le_refl])
    defect_norm 1 (by norm_num [mem_Icc])
  simpa using h

/-- The geometric truncation bound applies at order one with positive defect. -/
example :
    ‖error 1‖ ≤ 2 * (1 : ℝ) * params.R / (1 - params.R) *
      (2 * params.R / (1 + params.R)) ^ (1 : ℕ) := by
  simpa using carleman_error_norm_le params params_valid 1 (by norm_num)
    generator defect error (T := 1) (by norm_num [error]) (by unfold error; fun_prop)
    (fun s _ => error_derivative s)
    (fun s _ v => by
      rw [generator_energy]
      norm_num [params]
      nlinarith [sq_nonneg ‖v‖])
    (fun s hs => (defect_norm s hs).trans (by norm_num [params]))
    1 (by norm_num [mem_Icc])

/-- The normalized error theorem applies to vectors with different phases. -/
example :
    ‖‖Complex.I‖⁻¹ • Complex.I - ‖(1 : ℂ)‖⁻¹ • (1 : ℂ)‖ ≤ 2 * ‖Complex.I - 1‖ := by
  simpa using normalized_sub_norm_le (1 : ℂ) Complex.I one_ne_zero Complex.I_ne_zero

/-- The order threshold works for a nonzero perturbation at every order above it. -/
example :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      let y : ℝ := 1 + (N : ℝ) * (2 / 3 : ℝ) ^ N
      ‖‖y‖⁻¹ • y - ‖(1 : ℝ)‖⁻¹ • (1 : ℝ)‖ ≤ 1 / 4 ∧ y ≠ 1 := by
  obtain ⟨N₀, hN₀, hbound⟩ := exists_uniform_normalized_truncation_order (E := ℝ)
    (R := 1 / 2) (m := 1) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (hN₀.trans hN)
  let δ : ℝ := (N : ℝ) * (2 / 3 : ℝ) ^ N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  change ‖‖(1 + δ)‖⁻¹ • (1 + δ) - ‖(1 : ℝ)‖⁻¹ • (1 : ℝ)‖ ≤ 1 / 4 ∧ 1 + δ ≠ 1
  refine ⟨hbound N hN 1 (1 + δ) (by norm_num) ?_ (by linarith), by linarith⟩
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hδ]
  have hq : 2 * (1 / 2 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
  rw [hq]
  dsimp [δ]
  norm_num
  nlinarith [hδ]

end QatlibTests.Papers.FastForwardLi26
