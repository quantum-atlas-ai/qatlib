/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Resonance
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ShortTime
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the physical readout and bounding its speed

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Filter

variable (γ : ℝ) (w : V n d)

/-- Termwise derivative of (31), including the time-dependent phase. -/
theorem signal_derivative (t : ℝ) :
    HasDerivAt (signal γ w)
      (∑ i, phase (level γ w i) t * (-Complex.I * level γ w i) * weight γ w i) t := by
  have hs : signal γ w = fun s => ∑ i, phase (level γ w i) s * (weight γ w i : ℂ) :=
    funext (signal_sum γ w)
  rw [hs]
  apply HasDerivAt.fun_sum
  intro i _
  have hr : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt
  have h := (((hr.const_mul (-Complex.I)).mul_const
    (level γ w i : ℂ)).cexp).mul_const (weight γ w i : ℂ)
  simpa only [mul_one,phase] using h

/-- The complex derivative bound in (107) does not need a sign condition on γ. -/
theorem signal_speed (t : ℝ) :
    ‖deriv (signal γ w) t‖ ≤ (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  rw [(signal_derivative γ w t).deriv, ← absolute_moment γ w]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => by simp [phase_norm]

/-- For positive coupling the readout never vanishes. Both ordinary derivatives
in (107) therefore exist, and the first inequality holds even in absolute value. -/
theorem norm_signal_speed (hg : 0 < γ) (t : ℝ) :
    DifferentiableAt ℝ (fun s => ‖signal γ w s‖) t ∧
    |deriv (fun s => ‖signal γ w s‖) t| ≤ ‖deriv (signal γ w) t‖ ∧
    ‖deriv (signal γ w) t‖ ≤ (Real.sqrt ((n : ℝ)^d))⁻¹ := by
  have hp := (inv_pos.mpr (scale_pos n d)).trans_le (signal_floor γ w hg t)
  have hd := (signal_derivative γ w t).differentiableAt
  have hn := hd.norm ℂ (norm_pos_iff.mp hp)
  refine ⟨hn, ?_, signal_speed γ w t⟩
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto hn.hasDerivAt.tendsto_slope_zero.norm
    hd.hasDerivAt.tendsto_slope_zero.norm
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [norm_smul, norm_smul, Real.norm_eq_abs (‖_‖ - ‖_‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
