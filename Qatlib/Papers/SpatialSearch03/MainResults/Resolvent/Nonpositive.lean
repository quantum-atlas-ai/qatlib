/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.MomentumBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonpositive search couplings cannot improve the initial readout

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


variable {γ δ : ℝ} {w i : V n d} {r : ℕ}

theorem initial_probability (w : V n d) :
    ‖Uniform (V n d) w‖^2 = ((n:ℝ)^d)⁻¹ := by
  rw [Uniform,volume,Nat.cast_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
    Real.sq_sqrt (volume_pos n d).le]

/-- Energy conservation determines the sign of any change from the initial probability. -/
theorem nonpositive_rate (hg : γ ≤ 0) (w : V n d) (t : ℝ) :
    (n:ℝ)^d * success γ w t ≤ 1 := by
  have hs := kinetic_budget γ w t
  rw [initial_probability] at hs
  have hx : 0 ≤ ∑ m, energy m * coeff γ w t m ^ 2 :=
    sum_nonneg fun m _ => mul_nonneg (energy_nonneg m) (sq_nonneg _)
  have h := sub_nonpos.mp (hs.symm.trans_le (mul_nonpos_of_nonpos_of_nonneg hg hx))
  exact (mul_le_mul_of_nonneg_left h (volume_pos n d).le).trans_eq
    (mul_inv_cancel₀ (volume_pos n d).ne')

theorem zero_rate (w : V n d) (t : ℝ) :
    success 0 w t = ((n:ℝ)^d)⁻¹ := by
  have h := kinetic_budget 0 w t
  rw [zero_mul,initial_probability] at h
  exact sub_eq_zero.mp h.symm

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
