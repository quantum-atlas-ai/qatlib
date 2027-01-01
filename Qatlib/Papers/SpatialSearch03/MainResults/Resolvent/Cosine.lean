/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Paired translations give the centered cosine dispersion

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


/-- The step phase is unchanged on passing to centered representatives. -/
theorem step_re (m : V n d) (j : Fin d) :
    (wave m (step n j)).re = Real.cos (waveVector n m j) := by
  rw [wave_step,← Complex.exp_ofReal_mul_I_re]
  have h := ZMod.stdAddChar_coe (N := n) (m j).valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [h]
  congr 2
  simp only [waveVector,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Complex.ofReal_intCast]
  ring

/-- Evaluate every coordinate difference at a character. -/
theorem wave_difference (m x : V n d) (j : Fin d) :
    2 * wave m x - wave m (x + step n j) - wave m (x - step n j) =
      ((2 * (1 - Real.cos (waveVector n m j)) : ℝ) : ℂ) * wave m x := by
  have h := Complex.add_conj (wave m (step n j))
  rw [step_re,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  rw [wave_add,wave_sub]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -(wave m x) * h

theorem wave_laplacian (m x : V n d) :
    ∑ j, (2 * wave m x - wave m (x + step n j) - wave m (x - step n j)) =
      (dispersion (waveVector n m) : ℂ) * wave m x := by
  simp_rw [wave_difference]
  rw [← sum_mul,← Complex.ofReal_sum,← mul_sum,dispersion]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
