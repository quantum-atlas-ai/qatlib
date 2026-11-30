/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AncilFreeClfT14.MainResults.RectangleGrid
import Mathlib.Tactic.NormNum

/-! # Opposite shifts in the two rectangle-grid embeddings -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AncilFreeClfT14.MainResults
open Qatlib.Papers.AncilFreeClfT14.MainResults

private def singletonRectangle (t : ℝ) : GridRectangle := ⟨t, t, t, t⟩

private def zeroCoord : Zsqrt2 := ⟨0, 0⟩

/-- The two zero rectangles contain the unshifted origin. -/
example : rectangularGridPoint 0 zeroCoord zeroCoord ∈
    rectangleGrid (singletonRectangle 0) (singletonRectangle 0) := by
  rw [mem_rectangle_grid, rectangular_grid_point_iff]
  norm_num [GridRectangle.translate, singletonRectangle, OneDimGridProblem, Zsqrt2.toReal,
    Zsqrt2.bullet, Set.mem_Icc, zeroCoord]

/-- Unequal coordinates distinguish the two Cartesian factors. -/
example : rectangularGridPoint 0 ⟨1, 0⟩ ⟨2, 0⟩ ∈
    rectangleGrid ⟨1, 1, 2, 2⟩ ⟨1, 1, 2, 2⟩ := by
  rw [mem_rectangle_grid, rectangular_grid_point_iff]
  norm_num [GridRectangle.translate, OneDimGridProblem, Zsqrt2.toReal, Zsqrt2.bullet, Set.mem_Icc]

/-- The offset `ω` solves the grid when its second embedding is placed in the opposite rectangle. -/
example : rectangularGridPoint 1 zeroCoord zeroCoord ∈
    rectangleGrid (singletonRectangle (Real.sqrt 2 / 2))
      (singletonRectangle (-(Real.sqrt 2 / 2))) := by
  rw [mem_rectangle_grid, rectangular_grid_point_iff]
  norm_num [GridRectangle.translate, singletonRectangle, OneDimGridProblem, Zsqrt2.toReal,
    Zsqrt2.bullet, Set.mem_Icc, zeroCoord]

/-- Placing both rectangles at the positive offset excludes the odd-coset test point. -/
example : rectangularGridPoint 1 zeroCoord zeroCoord ∉
    rectangleGrid (singletonRectangle (Real.sqrt 2 / 2))
      (singletonRectangle (Real.sqrt 2 / 2)) := by
  rw [mem_rectangle_grid, rectangular_grid_point_iff]
  intro h
  have hbad := h.1.2.1
  change Real.sqrt 2 / 2 + (↑(1 : ℤ) : ℝ) * (Real.sqrt 2 / 2) ≤ zeroCoord.bullet.toReal at hbad
  norm_num [zeroCoord, Zsqrt2.toReal, Zsqrt2.bullet] at hbad
  linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
