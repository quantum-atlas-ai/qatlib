/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ReadoutStep

@[expose] public section

/-!
# An explicit local radius for a given layer budget

Absorb polynomial growth of the readout cone into half of the
exponential decay. The remaining logarithm includes the target
precision even when the readout has only one site. The layer budget
must apply to the neighborhoods at the chosen radius.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LayerRadius

open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep

/-- Constant in the bound on one coordinate of the cone. -/
def axis (C : ℝ) (b D d : ℕ) : ℝ :=
  2 * b * D + 1 + 32 * b * C * (d + 1)

/-- Prefactor for s output sites, depth b and original term diameter D. -/
def scale (C : ℝ) (b D d s : ℕ) : ℝ :=
  8 * (s * axis C b D d ^ d) * (b * mass C d)

/-- Sufficient radius, independent of the number of sites and of
the number of gates within each layer. -/
def radius (C : ℝ) (b D d s : ℕ) (ε : ℝ) : ℝ :=
  8 * C * Real.log (max 1 (scale C b D d s / ε))

variable {C v ε : ℝ} {b D d s : ℕ}

theorem nonneg (hC : 0 < C) : 0 ≤ radius C b D d s ε :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))

private theorem side (hC : 0 < C) (hv : 0 ≤ v) (b D d : ℕ) :
    (↑(2 * (b * (D + 2 * ⌊v⌋₊)) + 1 : ℕ) : ℝ) ≤
      axis C b D d * Real.exp (v / (8 * C * (d + 1))) := by
  let t := v / (8 * C * (d + 1))
  have ht : 0 ≤ t := by unfold t; positivity
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have hv' : v = (8 * C * (d + 1)) * t := by unfold t; field_simp
  have hvt : (⌊v⌋₊ : ℝ) ≤ 8 * C * (d + 1) * Real.exp t := by
    refine (Nat.floor_le hv).trans ?_
    rw [hv']
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (by positivity)
  have h₀ := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2 * b * D + 1 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hvt (show (0 : ℝ) ≤ 4 * b by positivity)
  push_cast
  unfold axis
  change _ ≤ _ * Real.exp t
  linarith only [h₀,h₁]

/-- The integer volume of the cone grows at most exponentially in half
the decay exponent. -/
theorem polynomial (hC : 0 < C) (hv : 0 ≤ v) (b D d : ℕ) :
    (↑((2 * (b * (D + 2 * ⌊v⌋₊)) + 1) ^ d : ℕ) : ℝ) ≤
      axis C b D d ^ d * Real.exp (v / (8 * C)) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (side hC hv b D d) d).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold axis; positivity)
  calc
    _ ≤ ((d : ℝ) + 1) * (v / (8 * C * (d + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

theorem decay (hC : 0 < C) (hv : 0 ≤ v) (b D d s : ℕ) :
    factor C v * (↑(s * (2 * (b * (D + 2 * ⌊v⌋₊)) + 1) ^ d : ℕ) * (b * mass C d)) ≤
      scale C b D d s * Real.exp (-(v / (8 * C))) := by
  have hm := mass_pos d hC
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (polynomial hC hv b D d) (Nat.cast_nonneg s)) (by positivity))
    (factor_pos C v).le).trans ?_
  unfold factor scale
  rw [show -(v / (8 * C)) = -v / (4 * C) + v / (8 * C) by ring, Real.exp_add]
  exact le_of_eq (by ring)

/-- The full error fits the desired tolerance, including all floor
operations from lattice counting. -/
theorem budget (hC : 0 < C) (hε : 0 < ε) (b D d s : ℕ) :
    let v := radius C b D d s ε
    factor C v * (↑(s * (2 * (b * (D + 2 * ⌊v⌋₊)) + 1) ^ d : ℕ) * (b * mass C d)) ≤ ε := by
  intro v
  refine (decay hC (show 0 ≤ v from nonneg hC) b D d s).trans ?_
  let K := scale C b D d s
  have h : v / (8 * C) = Real.log (max 1 (K / ε)) := by
    exact mul_div_cancel_left₀ _ (by positivity : (8 : ℝ) * C ≠ 0)
  have hp : 0 < max 1 (K / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [h, Real.exp_neg, Real.exp_log hp, ← div_eq_mul_inv, div_le_iff₀ hp, mul_comm ε]
  exact (div_le_iff₀ hε).mp (le_max_right _ _)

end Qatlib.Papers.QImagTime19.MainResults.LayerRadius
