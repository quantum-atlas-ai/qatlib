/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absorbing the outer Fourier contribution by energy conservation

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]


variable {γ t : ℝ} {r : ℕ} {w : V n 2}

theorem outer_amplitude (hs : r < n) (hg : 1024 ≤ γ) (h : (n:ℝ) ≤ γ * ((r:ℝ)+1))
    (w : V n 2) (t : ℝ) :
    ∑ m ∈ outside n r, coeff γ w t m ≤ ‖signal γ w t‖ * n / 2 := by
  have hh := mul_le_mul_of_nonneg_right (outside_bound hs hg h)
    (show 0 ≤ ∑ m, energy m * coeff γ w t m ^ 2 from
      sum_nonneg fun m _ => mul_nonneg (energy_nonneg _) (sq_nonneg _))
  have hu := (weighted_cauchy γ t w r).trans hh
  have hp := (kinetic_budget γ w t).trans_le (sub_le_self _ (sq_nonneg _))
  unfold success at hp
  apply le_of_sq_le_sq _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (n:ℝ))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
