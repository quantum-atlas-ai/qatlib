/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BoxSignal
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WeakMark
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Charged
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatticeSumBound
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatSum1Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite bounds throughout the two- and three-dimensional phase diagrams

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


variable {γ : ℝ}

theorem three_signal (hg : 0 < γ) (w : V n 3) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^3) ≤ 22 * boxFactor 3 ^ 2 * n := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  by_cases hc : 2 * latSum1 n 3 ≤ γ
  · refine (high_coupling γ w hg hc t).trans ?_
    have h1 := one_le_pow₀ (boxFactor_ge 3) (n := 2)
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg (boxFactor 3))]
  have hu : γ ≤ 11 := by
    have hl := latSum1_le (d := 3) (NeZero.pos n) (by decide)
    norm_num at hl
    linarith
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n 3 hg
  have hs := depth_mass γ w hg hu (by norm_num) (by decide) hd hf
  refine (scaled_bound γ w hg hd hf t).trans ?_
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem two_signal (hg : 0 < γ) (w : V n 2) (t : ℝ) :
    ‖signal γ w t‖ * Real.sqrt ((n : ℝ)^2) ≤ 8 * (1 + Real.log n) * boxFactor 2 ^ 2 := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  have hl := Real.log_nonneg hn
  by_cases hc : 2 * latSum1 n 2 ≤ γ
  · refine (high_coupling γ w hg hc t).trans ?_
    have h1 := one_le_pow₀ (boxFactor_ge 2) (n := 2)
    nlinarith [mul_nonneg hl (sq_nonneg (boxFactor 2))]
  have hu : γ ≤ 4 * (1 + Real.log n) := by
    linarith [latSum1_le_log (NeZero.pos n)]
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n 2 hg
  have hs := depth_mass γ w hg hu (by linarith) (by decide) hd hf
  refine (scaled_bound γ w hg hd hf t).trans ?_
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
