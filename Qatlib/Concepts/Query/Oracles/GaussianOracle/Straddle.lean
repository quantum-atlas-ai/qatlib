/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straddled register labels

Each real coordinate is encoded in the two grid labels next to its value.
The cosine and sine coefficients are normalized. Every nonzero label
is within one grid unit, so sufficiently separated positions have
disjoint support. Products of the coordinate amplitudes are normalized
on the Cartesian product of the labels.
-/

@[expose] public section

namespace Qatlib.Concepts.GaussianOracle.Straddle

open scoped BigOperators

/-- The grid cell containing a coordinate. -/
noncomputable def cell (ν x : ℝ) : ℤ := ⌊x / ν⌋

/-- The offset within a grid cell. -/
noncomputable def fract (ν x : ℝ) : ℝ := x / ν - cell ν x

/-- The angle used for the rotation of the two adjacent labels. -/
noncomputable def angle (ν x : ℝ) : ℝ := Real.pi / 2 * fract ν x

/-- The two register labels used by the straddle encoding. -/
noncomputable def labels (ν x : ℝ) : Finset ℤ := {cell ν x, cell ν x + 1}

/-- Equation for the straddle encoding in integer coordinates. -/
noncomputable def amp (ν x : ℝ) (j : ℤ) : ℝ :=
  if j = cell ν x then Real.cos (angle ν x)
  else if j = cell ν x + 1 then Real.sin (angle ν x) else 0

/-- Squared amplitudes on the two labels sum to one. -/
theorem amp_mass (ν x : ℝ) : ∑ j ∈ labels ν x, amp ν x j ^ 2 = 1 := by
  rw [labels, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [amp, add_comm]

/-- Every nonzero coordinate label lies strictly within one grid spacing. -/
theorem amp_ne_zero_distance (ν x : ℝ) (hν : 0 < ν) {j : ℤ} (h : amp ν x j ≠ 0) :
    |x - ν * (j : ℝ)| < ν := by
  have hf₀ : 0 ≤ fract ν x := sub_nonneg.mpr (Int.floor_le _)
  have hf₁ : fract ν x < 1 := sub_lt_iff_lt_add.mpr (by
    simp [cell, add_comm])
  have hs : x - ν * (j : ℝ) = ν * (x / ν - (j : ℝ)) := by
    field_simp
  rw [hs, abs_mul, abs_of_pos hν]
  have hfrac : |x / ν - (j : ℝ)| < 1 := by
    by_cases hj : j = cell ν x
    · subst j
      change |fract ν x| < 1
      exact (abs_of_nonneg hf₀).symm ▸ hf₁
    · have hj' : j = cell ν x + 1 := by
        by_contra h'
        exact h (by simp [amp, hj, h'])
      have hfpos : 0 < fract ν x := by
        by_contra! hn
        have hzero : fract ν x = 0 := le_antisymm hn hf₀
        exact h (by simp [amp, hj', angle, hzero])
      rw [hj', Int.cast_add, Int.cast_one, ← sub_sub]
      change |fract ν x - 1| < 1
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa using mul_lt_mul_of_pos_left hfrac hν

/-- A gap of two grid spacings leaves no common nonzero label. -/
theorem separated_amp (ν x y : ℝ) (hν : 0 < ν) (hxy : 2 * ν ≤ |x - y|) (j : ℤ) :
    amp ν x j * amp ν y j = 0 := by
  by_cases hx : amp ν x j = 0
  · rw [hx, zero_mul]
  by_cases hy : amp ν y j = 0
  · rw [hy, mul_zero]
  have hx' := amp_ne_zero_distance ν x hν hx
  have hy' := amp_ne_zero_distance ν y hν hy
  have hsub : x - y = (x - ν * (j : ℝ)) + -(y - ν * (j : ℝ)) := by ring
  have hlt : |x - y| < 2 * ν := by
    rw [hsub]
    apply (abs_add_le _ _).trans_lt
    rw [abs_neg]
    linarith
  exact (hlt.not_ge hxy).elim

/-- The straddle state on a finite product of coordinates. -/
noncomputable def pointAmp {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) (j : Fin n → ℤ) : ℝ :=
  ∏ i, amp ν (x i) (j i)

/-- The product of the two labels for every coordinate. -/
noncomputable def labelBox {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => labels ν (x i)

/-- The finite product straddle state is normalized. -/
theorem pointAmp_mass {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) :
    ∑ j ∈ labelBox ν x, pointAmp ν x j ^ 2 = 1 := by
  unfold pointAmp labelBox
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_univ_sum (fun i => labels ν (x i)) (fun i j => amp ν (x i) j ^ 2)]
  simp [amp_mass]

/-- If one coordinate has disjoint labels, so do the corresponding product
straddle states. -/
theorem pointAmp_separated {n : ℕ} (ν : ℝ) {x y : Fin n → ℝ}
    (hν : 0 < ν) (i : Fin n) (hxy : 2 * ν ≤ |x i - y i|) (j : Fin n → ℤ) :
    pointAmp ν x j * pointAmp ν y j = 0 := by
  rw [pointAmp, pointAmp, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (separated_amp ν _ _ hν hxy (j i))

end Qatlib.Concepts.GaussianOracle.Straddle
