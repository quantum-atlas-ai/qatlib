/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing relative detuning with the precision stated in Section 2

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

open CubicSpectrum

/-- The rate error in units of the negative five-halves power of n. -/
def offset (n : ℕ) (γ : ℝ) := |γ - gammaC n| * ((n:ℝ)^2 * Real.sqrt n)

/-- Bounds for the inverse of the critical-rate scale. -/
theorem rate_scale (hn : 6 ≤ n) :
    1/18 ≤ (n:ℝ) * refRate n ∧ (n:ℝ) * refRate n ≤ 1 := by
  have hp := count_pos (n:=n) (by omega)
  have h : (6:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₀,h₁⟩ := volume hn
  rw [refRate,← mul_div_assoc,mass,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [h,h₁,sq_nonneg (n:ℝ)]
  · have hm : (n:ℝ)+12 ≤ (n:ℝ)^2 := by nlinarith only [h]
    linarith only [h₀,mul_le_mul_of_nonneg_left hm (by linarith : (0:ℝ) ≤ n)]

/-- Vertex square-root bounds without using real-power notation. -/
theorem count_scale (hn : 6 ≤ n) :
    (n:ℝ)*Real.sqrt n ≤ 4*Real.sqrt (n.choose 3) ∧
    Real.sqrt (n.choose 3) ≤ (n:ℝ)*Real.sqrt n := by
  obtain ⟨h₀,h₁⟩ := volume hn
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [h₀,Nat.cast_nonneg (α:=ℝ) (n.choose 3)]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [h₁]

/-- The same multiplicative scale relates any two rates, independent of their signs. -/
theorem conversion (hn : 6 ≤ n) :
    (n:ℝ)^2 * Real.sqrt n ≤ 4 * (Real.sqrt (n.choose 3) / refRate n) ∧
    Real.sqrt (n.choose 3) / refRate n ≤ 18 * ((n:ℝ)^2 * Real.sqrt n) := by
  obtain ⟨hu,hv⟩ := count_scale hn
  obtain ⟨h₀,h₁⟩ := rate_scale hn
  have hp := refRate_pos hn
  rw [← mul_div_assoc, le_div_iff₀ hp,div_le_iff₀ hp]
  have hx : 0 ≤ (n:ℝ) * Real.sqrt n := by positivity
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_left h₁ hx]
  · linarith only [hv,mul_le_mul_of_nonneg_left h₀ hx]

/-- The center of the absolute rate error can be changed exactly. -/
theorem factored (hn : 6 ≤ n) (γ : ℝ) :
    detuning n γ = |γ-refRate n| * (Real.sqrt (n.choose 3) / refRate n) := by
  have hp := refRate_pos hn
  rw [detuning,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div,mul_div_assoc]

/-- The necessary bound is centered on the actual expression in (7). -/
theorem to_offset (hn : 6 ≤ n) (γ : ℝ) :
    offset n γ ≤ 4 * (detuning n γ + detuning n (gammaC n)) := by
  rw [offset,factored hn,factored hn]
  have hv := abs_sub_le γ (refRate n) (gammaC n)
  rw [abs_sub_comm (refRate n)] at hv
  refine (mul_le_mul hv (conversion hn).1 (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Conversely, a perturbation of (7) on a smaller scale has vanishing detuning. -/
theorem from_offset (hn : 6 ≤ n) (γ : ℝ) :
    detuning n γ ≤ 18 * offset n γ + detuning n (gammaC n) := by
  rw [offset,factored hn,factored hn]
  have h₀ := abs_sub_le γ (gammaC n) (refRate n)
  have hp := refRate_pos hn
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity :
    0 ≤ Real.sqrt (n.choose 3)/refRate n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (conversion hn).2 (abs_nonneg (γ-gammaC n))]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
