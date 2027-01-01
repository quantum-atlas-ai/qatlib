/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.CoefficientBound
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# The comparison optimized in Section IV

We retain the comparison in [ElgartHagedorn2012SwitchAdiab, (IV.2)]
before the continuous relaxation. The power index x = 3N+1 lies on
a lattice of spacing three. The estimate actually proved for each
coefficient also has a geometric penalty 121⁻ᴺ.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

/-- The real power index x = 3N+1 for truncation order N. -/
def index (N : ℕ) : ℝ := 3 * (N : ℝ) + 1

/-- The dimensionless ratio appearing in the Nth power after factoring the
remainder comparison, with radius ρ = 2CR. -/
def ratio (α ρ g τ x : ℝ) : ℝ := ρ ^ 3 * x ^ (6 * α) / (τ * g ^ 2)

/-- The unweighted scalar remainder comparison from (IV.2), with the leading
factor and the Nth power of the ratio displayed separately. -/
def comparison (α ρ g τ : ℝ) (N : ℕ) : ℝ :=
  ρ / g * index N ^ (2 * α) * ratio α ρ g τ (index N) ^ N

/-- The power index is positive even at truncation order zero. -/
theorem index_pos (N : ℕ) : 0 < index N := by unfold index; positivity

/-- The remainder comparison is positive at positive radius, gap and duration. -/
theorem comparison_pos (α : ℝ) {ρ g τ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (N : ℕ) : 0 < comparison α ρ g τ N := by
  have h := index_pos N
  unfold comparison ratio
  positivity

private theorem cube (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 * α)) ^ (3 : ℕ) = x ^ (6 * α) := by
  rw [← Real.rpow_mul_natCast hx, show 2 * α * (↑(3 : ℕ) : ℝ) = 6 * α by push_cast; ring]

/-- The factored comparison equals the original expression before moving
powers of τ and g into a cube root in (IV.2). -/
theorem equation_IV_2 (α ρ g τ : ℝ) (N : ℕ) :
    comparison α ρ g τ N = (τ⁻¹) ^ N * (g⁻¹) ^ (2 * N + 1) *
        (ρ * (index N) ^ (2 * α)) ^ (3 * N + 1) := by
  unfold comparison ratio
  rw [pow_succ _ (3 * N), pow_mul, mul_pow _ _ 3, cube α (index_pos N).le,
    pow_succ _ (2 * N), pow_mul _ 2 N]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The jth instantaneous correction has precisely the jth power of the
ratio at x=3j divided by 121, including the constant term at j=0. -/
theorem correction_factor (α ρ g τ : ℝ) (j : ℕ) :
    (τ⁻¹) ^ j * bound α ρ g j 0 = (ratio α ρ g τ (3 * j) / 121) ^ j := by
  unfold bound scale growth ratio
  rw [zero_add, Nat.add_zero, Real.rpow_mul_natCast (by positivity), pow_mul _ 3 j,
    pow_mul _ 2 j, pow_mul _ 3 j, cube α (by positivity)]
  push_cast
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The last derivative term in the certified finite error equals the (IV.2)
comparison times the improved coefficient penalty 121⁻ᴺ. -/
theorem remainder_factor (α ρ g τ : ℝ) (N : ℕ) :
    (τ⁻¹) ^ N * bound α ρ g N 1 = ((121 : ℝ)⁻¹) ^ N * comparison α ρ g τ N := by
  rw [equation_IV_2, bound, scale, growth, Real.rpow_mul_natCast (by positivity),
    Nat.add_comm 1 (3 * N), mul_pow]
  have hx : (↑(3 * N + 1 : ℕ) : ℝ) = index N := by simp [index]
  rw [hx]
  ring

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
