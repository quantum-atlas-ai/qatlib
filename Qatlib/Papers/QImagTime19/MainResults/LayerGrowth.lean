/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LayerColoring

@[expose] public section

/-!
# Dependence of cone volume and depth on the QITE radius

Enlarging the gate support changes the coloring, the depth and the
diameter used for the readout bound. All three are bounded here at the
same radius. The exponents in the resulting estimate are functions of
the spatial dimension alone.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LayerGrowth

open Qatlib.Papers.QImagTime19.MainResults.LayerColoring

/-- A depth coefficient at a given spatial scale a. -/
def layers (a : ℝ) (n k r d : ℕ) : ℝ :=
  n * (k * (4 * a + 1) ^ d * r + 1)

/-- A bound on the side length per exponential factor. -/
def side (a : ℝ) (n k r d D : ℕ) : ℝ :=
  2 * (layers a n k r d * (D + 2 * a)) + 1

/-- The integer side length in the cone estimate. -/
def width (v : ℝ) (b D : ℕ) : ℕ := 2 * (b * (D + 2 * ⌊v⌋₊)) + 1

variable {a v z : ℝ}

private theorem plus_one {x y z : ℝ} (hz : 1 ≤ z) (h : x ≤ y * z) : x + 1 ≤ (y + 1) * z := by
  rw [add_mul, one_mul]
  exact add_le_add h hz

private theorem cells (hv : 0 ≤ v) (hz : 1 ≤ z) (ha : v ≤ a * z) :
    2 * (⌊v + v⌋₊ : ℝ) + 1 ≤ (4 * a + 1) * z := by
  apply plus_one hz
  linarith [Nat.floor_le (add_nonneg hv hv)]

/-- A palette for all n rounds grows at most as the d-th power of z. -/
theorem depth (hv : 0 ≤ v) (hz : 1 ≤ z) (ha : v ≤ a * z) (n k r d : ℕ) :
    (↑(n * colors k r d v) : ℝ) ≤ layers a n k r d * z ^ d := by
  have h := pow_le_pow_left₀ (by positivity) (cells hv hz ha) d
  rw [mul_pow] at h
  unfold layers colors
  push_cast
  rw [mul_assoc (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply plus_one (one_le_pow₀ hz)
  calc
    _ ≤ k * ((4 * a + 1)^d * z^d) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The original diameter and the chosen radius contribute one
additional power for each coordinate of the readout cone. -/
theorem axis (hv : 0 ≤ v) (hz : 1 ≤ z) (ha : v ≤ a * z) (n k r d D : ℕ) :
    (↑(width v (n * colors k r d v) D) : ℝ) ≤ side a n k r d D * z ^ (d+1) := by
  have h : (↑(D + 2 * ⌊v⌋₊ : ℕ) : ℝ) ≤ (D + 2 * a) * z := by
    have h' := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    push_cast
    linarith [Nat.floor_le hv]
  unfold width side
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  apply plus_one (one_le_pow₀ hz)
  have hd := depth hv hz ha n k r d
  calc
    _ ≤ 2 * ((layers a n k r d * z^d) * ((D + 2*a)*z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd h (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd))
        (by norm_num)
    _ = _ := by rw [pow_succ]; ring

/-- Combined depth and volume factor for a fixed incidence bound. -/
theorem combined (hv : 0 ≤ v) (hz : 1 ≤ z) (ha : v ≤ a * z) (n k r d D : ℕ) :
    let b := n * colors k r d v
    (↑(width v b D ^ d : ℕ) : ℝ) * b ≤
      side a n k r d D ^ d * layers a n k r d * z ^ ((d+1)^2) := by
  intro b
  rw [Nat.cast_pow]
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) (axis hv hz ha n k r d D) d
  have hl := depth hv hz ha n k r d
  refine (mul_le_mul hw hl (Nat.cast_nonneg _) ((by positivity : (0 : ℝ) ≤ _).trans hw)).trans ?_
  rw [mul_pow, ← pow_mul]
  have hp := pow_le_pow_right₀ hz (show (d+1)*d + d ≤ (d+1)^2 by nlinarith)
  rw [pow_add] at hp
  have hz' : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left (hv.trans ha) hz'
  have hn : 0 ≤ side a n k r d D ^ d * layers a n k r d := by
    unfold side layers
    positivity
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hp hn)

end Qatlib.Papers.QImagTime19.MainResults.LayerGrowth
