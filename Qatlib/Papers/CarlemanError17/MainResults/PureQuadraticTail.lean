/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact error of the scalar pure-quadratic lift

[ForetsPouly2017], [fixed preprint](https://arxiv.org/pdf/1711.02552v1),
uses the quadratic lift (19)–(21) and compares the solution to an
order-`N` truncation in Theorem 4.3. With zero linear term and scalar
quadratic coefficient, the first component is the partial geometric
sum. Its exact tail is defined at every time away from the scalar pole.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.CarlemanError17

/-- Closed-form solution of the scalar pure-quadratic equation away from its pole. -/
noncomputable def pureQuadraticExact (b x₀ t : ℝ) : ℝ := x₀ / (1 - b * x₀ * t)

/-- The first-component geometric polynomial through degree `N - 1`. -/
noncomputable def pureQuadraticTaylor (b x₀ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  x₀ * ∑ j ∈ Finset.range N, (b * x₀ * t) ^ j

/-- The rational expression obeys the scalar ODE wherever its denominator is nonzero. -/
theorem pure_quadratic_hasDerivAt (b x₀ t : ℝ) (hpole : 1 - b * x₀ * t ≠ 0) :
    HasDerivAt (pureQuadraticExact b x₀) (b * (pureQuadraticExact b x₀ t) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - b * x₀ * s) (-(b * x₀)) t := by
    change HasDerivAt ((fun _ : ℝ => 1) - (fun s : ℝ => b * x₀ * s)) (-(b * x₀)) t
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (b * x₀))
  have hcoef : (0 * (1 - b * x₀ * t) - x₀ * (-(b * x₀))) / (1 - b * x₀ * t) ^ 2 =
      b * (pureQuadraticExact b x₀ t) ^ 2 := by
    rw [pureQuadraticExact, div_pow]
    ring
  have h := (hasDerivAt_const t x₀).div hd hpole
  rw [hcoef] at h
  exact h

/-- The finite-order error is exactly the geometric tail away from the pole. -/
theorem pure_quadratic_taylor_error (b x₀ : ℝ) (N : ℕ) (t : ℝ)
    (hpole : 1 - b * x₀ * t ≠ 0) :
    pureQuadraticExact b x₀ t - pureQuadraticTaylor b x₀ N t =
      x₀ * (b * x₀ * t) ^ N / (1 - b * x₀ * t) := by
  let q := b * x₀ * t
  have hsum : (1 - q) * (∑ j ∈ Finset.range N, q ^ j) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  change x₀ / (1 - q) - x₀ * (∑ j ∈ Finset.range N, q ^ j) = x₀ * q ^ N / (1 - q)
  have hq : 1 - q ≠ 0 := hpole
  field_simp
  calc
    _ = x₀ - x₀ * ((1 - q) * ∑ j ∈ Finset.range N, q ^ j) := by ring
    _ = _ := by rw [hsum]; ring

end Qatlib.Papers.CarlemanError17
