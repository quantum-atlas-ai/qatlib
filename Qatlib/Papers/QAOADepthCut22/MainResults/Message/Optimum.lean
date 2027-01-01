/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneReadout
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The sharp depth-one value in Table 1

The finite-degree formula and the degree limit give an explicit real
objective. The tangent line to the exponential bounds it at every
angle pair, without selecting a finite search region or assuming
optimality of the angles in Table 1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

open Filter Topology

namespace OneLayer

/-- Closed form of the limiting objective at depth one. -/
theorem infinite_value (β γ : ℝ) :
    nuPInf (angle β) (angle γ) =
      ((Real.sin (4*β) * γ * Real.exp (-2*γ^2) : ℝ) : ℂ) := by
  have hd : Tendsto (damping γ) atTop (𝓝 (Complex.exp (-(1/2:ℂ) * ((2*γ:ℝ) : ℂ)^2))) := by
    apply (Complex.tendsto_one_add_pow_exp_of_tendsto (cosine_difference (2*γ))).congr
    intro D
    simp [damping]
  refine tendsto_nhds_unique (degree_limit (angle β) (angle γ)) ?_
  have h := ((sine_kernel_limit_complex (2*γ)).const_mul
    ((Real.sin (4*β) : ℂ)/2)).mul hd
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp,
    show ((-2*γ^2:ℝ):ℂ) = -(1/2:ℂ) * ((2*γ:ℝ):ℂ)^2 by push_cast; ring,
    show (Real.sin (4*β) : ℂ) * (γ:ℂ) =
      (Real.sin (4*β) : ℂ)/2 * ((2*γ:ℝ):ℂ) by push_cast; ring]
  apply h.congr
  intro D
  rw [value]
  ring

/-- An upper bound holding on the whole plane of real angles. -/
theorem sharp_bound (β γ : ℝ) :
    (nuPInf (angle β) (angle γ)).re ≤ 1/2 * Real.exp (-(1/2)) := by
  rw [infinite_value,Complex.ofReal_re]
  have hs : Real.sin (4*β) * γ ≤ |γ| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hh : 2 * |γ| ≤ Real.exp (2 * γ^2 - 1/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [sq_abs γ,sq_nonneg (2*|γ|-1)]
  calc
    _ ≤ 1/2 * Real.exp (2*γ^2 - 1/2) * Real.exp (-2*γ^2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs,hh]) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add,show 2*γ^2 - 1/2 + -2*γ^2 = -(1/2) by ring]

/-- The first entry of Table 1 is the rounded value of a global maximum.
The two attaining angles are given in the paper's normalized convention. -/
theorem table_one_maximum :
    IsGreatest (Set.range (fun x : ℝ × ℝ =>
      (nuPInf (angle x.1) (angle x.2)).re)) (1/2 * Real.exp (-(1/2))) := by
  refine ⟨⟨(Real.pi/8, 1/2), ?_⟩, ?_⟩
  · simp only [infinite_value,Complex.ofReal_re]
    rw [show (4:ℝ)*(Real.pi/8) = Real.pi/2 by ring,Real.sin_pi_div_two,one_mul]
    norm_num
  · rintro _ ⟨x,rfl⟩
    exact sharp_bound _ _

/-- Certified decimal enclosure. Both endpoints round to the first
entry 0.3033 of Table 1 at four decimal places. -/
theorem table_one_rounding :
    0.3032653298 < 1/2 * Real.exp (-(1/2)) ∧
      1/2 * Real.exp (-(1/2)) < 0.3032653300 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hp := Real.exp_pos (1/2)
  have hs : Real.exp (1/2)^2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · nlinarith only [hs,hp,Real.exp_one_lt_d9]
  · nlinarith only [hs,hp,Real.exp_one_gt_d9]

end OneLayer

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
