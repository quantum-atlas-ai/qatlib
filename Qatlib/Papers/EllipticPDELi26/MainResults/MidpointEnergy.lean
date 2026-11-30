/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact Ritz detail energy on a bisected parent cell

[Li2026EllipticPDE], [fixed preprint](https://arxiv.org/pdf/2606.01270v2),
Example 5.8, uses the midpoint hat multiplied by `√h` on a parent of
length `2h`. Integrating the constant slopes over both halves gives
energy `2a`. Pairing the hat with a coarse affine function gives zero.
-/

@[expose] public section

namespace Qatlib.Papers.EllipticPDELi26

/-- Energy pairing of two piecewise-affine profiles on two cells of length `h`. -/
noncomputable def twoCellEnergy (h a l m r l' m' r' : ℝ) : ℝ :=
  a * h * (((m - l) / h) * ((m' - l') / h) + ((r - m) / h) * ((r' - m') / h))

/-- The midpoint hat is energy-orthogonal to the profile with equal slopes on both cells. -/
theorem midpoint_coarse_energy_eq_zero (h a l r : ℝ) :
    twoCellEnergy h a 0 (Real.sqrt h) 0 l ((l + r) / 2) r = 0 := by
  unfold twoCellEnergy
  simp only [div_eq_mul_inv]
  ring

/-- The energy-scale factor `√h` removes the mesh width from the midpoint energy. -/
theorem midpoint_self_energy (h a : ℝ) (hh : 0 < h) :
    twoCellEnergy h a 0 (Real.sqrt h) 0 0 (Real.sqrt h) 0 = 2 * a := by
  have hsq := Real.sq_sqrt hh.le
  calc
    _ = 2 * a * ((Real.sqrt h) ^ 2 / h) := by
      unfold twoCellEnergy
      field_simp [hh.ne']
      ring
    _ = _ := by rw [hsq, div_self hh.ne', mul_one]

/-- The single-parent correction coefficient is the squared injection scale over the energy. -/
theorem midpoint_detail_multiplier (h a : ℝ) (hh : 0 < h) :
    h ^ 2 / twoCellEnergy h a 0 (Real.sqrt h) 0 0 (Real.sqrt h) 0 = h ^ 2 / (2 * a) := by
  rw [midpoint_self_energy h a hh]

end Qatlib.Papers.EllipticPDELi26
