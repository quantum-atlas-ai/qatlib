/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.WeightedConvolution

@[expose] public section

/-!
# A separable majorant for the adiabatic coefficients

For [ElgartHagedorn2012SwitchAdiab, (III.1)] we use ρ = 2CR. The
stronger geometric penalty 121⁻ⁿ is multiplicative in the coefficient
order. The argument treats each gap g in (0,1] individually.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Majorant

open Finset Weights

/-- The order scale separates the gap, the derivative radius ρ and the coefficient index n.
At derivative order k the gap exponent is 2n + k. -/
def scale (ρ g : ℝ) (n k : ℕ) : ℝ :=
  ρ ^ (k + 3 * n) * (g⁻¹) ^ (2 * n + k) * ((121 : ℝ)⁻¹) ^ n

/-- An upper envelope for the kth derivative of the nth adiabatic coefficient.
Its Gevrey order is k + 3n, with exponent twice the Hamiltonian exponent α. -/
def bound (α ρ g : ℝ) (n k : ℕ) : ℝ :=
  scale ρ g n k * growth (2 * α) (k + 3 * n)

/-- The scale is strictly positive whenever the gap and radius are positive. -/
theorem scale_pos {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (n k : ℕ) :
    0 < scale ρ g n k := by
  unfold scale
  positivity

/-- The majorant stays positive for every coefficient and derivative order. -/
theorem bound_pos (α : ℝ) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (n k : ℕ) :
    0 < bound α ρ g n k :=
  mul_pos (scale_pos hρ hg _ _) (growth_pos _ _)

/-- At the zeroth coefficient and derivative the majorant is exactly one. -/
@[simp] theorem bound_zero (α ρ g : ℝ) : bound α ρ g 0 0 = 1 := by
  simp [bound, scale]

/-- The product of the scales for two factors is the scale for their combined orders. -/
theorem scale_mul (ρ g : ℝ) (i j a b : ℕ) :
    scale ρ g i a * scale ρ g j b = scale ρ g (i + j) (a + b) := by
  unfold scale
  rw [show a + b + 3 * (i + j) = (a + 3 * i) + (b + 3 * j) by omega,
    show 2 * (i + j) + (a + b) = (2 * i + a) + (2 * j + b) by omega]
  simp only [pow_add]
  ring

private theorem eleven (n : ℕ) : 10 * (n : ℝ) + 0.3 ≤ 11 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 11 by norm_num) (n := n)]

/-- The geometric penalty at coefficient order n implies the printed denominator
(10n + 0.3)². With ρ equal to 2CR the resulting estimate is exactly (III.1). -/
theorem printed (α : ℝ) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (n k : ℕ) :
    bound α ρ g n k ≤ (1 / (10 * (n : ℝ) + 0.3) ^ 2) * (g⁻¹) ^ (2 * n + k) *
      (ρ * (↑(k + 3 * n : ℕ) : ℝ) ^ (2 * α)) ^ (k + 3 * n) := by
  have hp : ((121 : ℝ)⁻¹) ^ n ≤ 1 / (10 * (n : ℝ) + 0.3) ^ 2 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    convert pow_le_pow_left₀ (by positivity) (eleven n) 2 using 1
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  unfold bound scale growth
  rw [Real.rpow_mul_natCast (by positivity), mul_pow]
  calc
    _ ≤ ρ ^ (k + 3 * n) * (g⁻¹) ^ (2 * n + k) * (1 / (10 * (n : ℝ) + 0.3) ^ 2) *
        ((↑(k + 3 * n : ℕ) : ℝ) ^ (2 * α)) ^ (k + 3 * n) := by gcongr
    _ = _ := by ring

end Qatlib.Papers.SwitchAdiab12.MainResults.Majorant
