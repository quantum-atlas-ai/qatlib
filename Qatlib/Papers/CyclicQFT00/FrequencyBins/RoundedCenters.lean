/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Decoding the centres of Fourier sampling windows

[HalesHallgren2000], Algorithm 1, step 4, and the display after Lemma 1
(p. 516), use a rounded frequency centre and an integer offset. A strict
half-spacing condition makes the register split unique on an integer
grid. We also check an overlapping window for a nonintegral grid.
This treats signed frequency labels before reducing modulo the transform
size. It does not estimate the size of the Fourier tails.

* [Conference paper](https://doi.org/10.1109/SFCS.2000.892139)
-/

namespace Qatlib.Papers.CyclicQFT00

/-- Centres at least a spacing apart give disjoint signed windows
when both offsets are strictly within half that spacing. -/
theorem offset_eq_of_separated_centres {a b u v spacing : ℤ}
    (ha : 2 * |u| < spacing) (hb : 2 * |v| < spacing)
    (hsep : a ≠ b → spacing ≤ |a - b|)
    (h : a + u = b + v) : a = b ∧ u = v := by
  have hcentres : a = b := by
    by_contra hne
    have heq : a - b = v - u := by omega
    have hdist := abs_sub_le v (0 : ℤ) u
    rw [sub_zero, zero_sub, abs_neg] at hdist
    have hbound := hsep hne
    rw [heq] at hbound
    omega
  exact ⟨hcentres, by omega⟩

/-- For an exact integer oversampling ratio, the centre and offset in step 4
are uniquely determined on the strict window. -/
theorem integer_grid_unique {i j u v spacing : ℤ} (hspacing : 0 < spacing)
    (hu : 2 * |u| < spacing) (hv : 2 * |v| < spacing)
    (h : spacing * i + u = spacing * j + v) : i = j ∧ u = v := by
  have hsep : spacing * i ≠ spacing * j → spacing ≤ |spacing * i - spacing * j| := by
    intro hne
    have hi : i - j ≠ 0 := by
      intro hz
      have hij : i = j := by omega
      exact hne (by rw [hij])
    have habs : 1 ≤ |i - j| :=
      Int.add_one_le_iff.mpr (abs_pos.mpr hi)
    rw [← mul_sub, abs_mul, abs_of_pos hspacing]
    simpa using mul_le_mul_of_nonneg_left habs hspacing.le
  obtain ⟨hc, ht⟩ := offset_eq_of_separated_centres hu hv hsep h
  exact ⟨mul_left_cancel₀ (ne_of_gt hspacing) hc, ht⟩

/-- For p = 3 and q = 8, the nearest centres for indices 1 and 2 are 3
and 5. Their offsets 1 and −1 both obey the strict source window,
yet they encode the same frequency. -/
theorem rounded_windows_overlap :
    (3 : ℤ) + 1 = 5 + (-1) ∧ (2 : ℤ) * 3 * |(1 : ℤ)| < 8 ∧
      (2 : ℤ) * 3 * |(-1 : ℤ)| < 8 ∧
      |3 * (3 : ℤ) - 8| * 2 < 3 ∧ |3 * (5 : ℤ) - 16| * 2 < 3 := by
  norm_num

end Qatlib.Papers.CyclicQFT00
