/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Precision
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.FirstOrder
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact rate threshold and the second term of the perturbation series

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

open Asymptotics CubicSpectrum

/-- An error little-o of the stated width is exactly a vanishing scaled error. -/
theorem width (rate : ℕ → ℝ) :
    (fun n => rate n - gammaC n) =o[atTop]
        (fun n : ℕ => 1/((n:ℝ)^2*Real.sqrt n)) ↔
      Tendsto (fun n => offset n (rate n)) atTop (𝓝 0) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with n hn h
    exact False.elim ((show 1/((n:ℝ)^2*Real.sqrt n) ≠ 0 by positivity) h))]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h (n : ℕ) : ‖(rate n - gammaC n) / (1/((n:ℝ)^2 * Real.sqrt n))‖ =
      offset n (rate n) := by
    rw [one_div,div_inv_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (n:ℝ)^2 * Real.sqrt n)]
    rfl
  simp only [h]

/-- The requested little-o threshold is necessary even with arbitrarily chosen
observation times and sufficient with the nominal time. -/
theorem criterion (rate : ℕ → ℝ) :
    (∃ p time, samples p rate time ∧ Tendsto p atTop (𝓝 1)) ↔
      (fun n => rate n - gammaC n) =o[atTop] (fun n : ℕ => 1/((n:ℝ)^2*Real.sqrt n)) :=
  (possible rate).trans (width rate).symm

/-- The reference rate itself witnesses the claimed accuracy of the explicit
expansion, without postulating a finite perfect-transfer rate. -/
theorem matched_reference :
    (fun n : ℕ => refRate n - gammaC n) =o[atTop]
      (fun n : ℕ => 1/((n:ℝ)^2 * Real.sqrt n)) := by
  rw [width,← equivalent]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  rw [detuning,div_self (refRate_pos hn).ne',sub_self,abs_zero,zero_mul]

/-- A nonzero constant error at the threshold already prevents convergence
to perfect success, no matter how the time is chosen. -/
theorem sharp (b : ℝ) (hb : b ≠ 0) :
    ¬ ∃ p time, samples p (fun n => gammaC n + b/((n:ℝ)^2 * Real.sqrt n)) time ∧
      Tendsto p atTop (𝓝 1) := by
  rw [possible]
  intro h
  have hh : Tendsto (fun n : ℕ => offset n (gammaC n+b/((n:ℝ)^2*Real.sqrt n)))
      atTop (𝓝 |b|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [offset,add_sub_cancel_left,abs_div,abs_of_pos (by positivity :
        0 < (n:ℝ)^2 * Real.sqrt n),div_mul_cancel₀ _ (by positivity)]
  exact hb (abs_eq_zero.mp (tendsto_nhds_unique hh h))

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
