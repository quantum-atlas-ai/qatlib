/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.KernelDeriv
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BandRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform bounds on the positive lattice resolvent

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- A dimension-only bound for one plus a free Fourier energy. -/
def energyCap (d : ℕ) := 1 + 4*(d:ℝ)

/-- A dimension-only bound for the rescaled logarithmic derivative. -/
def slopeCap (d : ℕ) := 4*energyCap d

/-- The energy scale is at least one in every dimension. -/
theorem energyCap_ge (d : ℕ) : 1 ≤ energyCap d :=
  le_add_of_nonneg_right (by positivity)

/-- The common first derivative scale is at least one. -/
theorem slopeCap_ge (d : ℕ) : 1 ≤ slopeCap d := by
  unfold slopeCap
  linarith [energyCap_ge d]

/-- The periodic difference stencil has a bounded upper band edge. -/
theorem energy_le (m : V n d) : energy m ≤ 4*d := by
  rw [energy,← band_point]
  exact (band_range _).2

omit [NeZero n] in
/-- The product with the positive free resolvent denominator is one. -/
theorem kernel_identity (m : V n d) (y : ℝ) :
    (1+y^2*energy m)*kernel m y = 1 :=
  mul_inv_cancel₀ (denominator_pos m y).ne'

/-- A pointwise lower bound on the kernel including the initial endpoint. -/
theorem kernel_lower (m : V n d) (hy : 0 ≤ y) :
    1 ≤ energyCap d * (1+y)^2 * kernel m y := by
  nth_rw 1 [← kernel_identity m y]
  apply mul_le_mul_of_nonneg_right _ (kernel_range m y).1.le
  have h := mul_le_mul_of_nonneg_left (energy_le m) (sq_nonneg y)
  unfold energyCap
  linarith [Nat.cast_nonneg (α:=ℝ) d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hy,
    sq_nonneg y]

/-- The mean ground depth cannot vanish faster than the pointwise lower bound. -/
theorem depth_lower (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    1 ≤ energyCap d * (1+y)^2 * depth n d y := by
  have h := sum_le_sum (s:=univ) fun (m : V n d) _ => kernel_lower m hy
  rw [sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow,mul_one,← mul_sum] at h
  rw [depth,← mul_div_assoc,le_div_iff₀ (volume_pos n d),one_mul]
  exact h

/-- The normalized reciprocal cuts off the quadratic growth in y uniformly. -/
theorem damped_energy (m : V n d) (y : ℝ) :
    (1+y)^2 * energy m * kernel m y ≤ 2*energyCap d := by
  have h := (kernel_range m y)
  have he := energy_nonneg m
  have h1 := (mul_le_of_le_one_right he h.2).trans (energy_le m)
  have h2 := mul_le_mul_of_nonneg_right
    (show (1+y)^2 ≤ 2*(1+y^2) by linarith [sq_nonneg (1-y)]) (mul_nonneg he h.1.le)
  unfold energyCap
  linarith [kernel_identity m y]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
