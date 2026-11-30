/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AncilFreeClfT14.MainResults.LegacyAlgebra
public import Qatlib.Papers.AncilFreeClfT14.MainResults.LegacyInterval
import Mathlib.Tactic.Ring

/-!
# The two-coset enumeration of an upright rectangle grid

The two embeddings in [RossSelinger2016], Lemma 5.6, give opposite
translations of the rectangles in the odd coset. The finite result below
is obtained from Cartesian products of one-dimensional solution sets
and contains exactly the cyclotomic coefficient vectors that satisfy the
original rectangle constraints.

[Versioned source](https://arxiv.org/html/1403.2975v3)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AncilFreeClfT14.MainResults

open Qatlib.Papers.AncilFreeClfT14.MainResults
open Qatlib.Papers.AncilFreeClfT14.MainResults.Legacy
open scoped Classical

/-- A closed upright rectangle specified by its real and imaginary bounds. -/
structure GridRectangle where
  xmin : ℝ
  xmax : ℝ
  ymin : ℝ
  ymax : ℝ

/-- The complex points whose coordinates lie in the two closed intervals. -/
def GridRectangle.points (A : GridRectangle) : Set ℂ :=
  {z | z.re ∈ Set.Icc A.xmin A.xmax ∧ z.im ∈ Set.Icc A.ymin A.ymax}

/-- Translation by the same real amount on both coordinates. -/
def GridRectangle.translate (A : GridRectangle) (t : ℝ) : GridRectangle :=
  ⟨A.xmin + t, A.xmax + t, A.ymin + t, A.ymax + t⟩

/-- Encode `x + iy + eω` in the existing cyclotomic coefficient representation. -/
def rectangularGridPoint (e : ℤ) (x y : Zsqrt2) : Zomega :=
  ⟨y.b - x.b, y.a, y.b + x.b + e, x.a⟩

/-- The cyclotomic coefficient encoding has the indicated complex value. -/
theorem rectangular_grid_point_complex (e : ℤ) (x y : Zsqrt2) :
    (rectangularGridPoint e x y).toComplex =
      x.toComplex + y.toComplex * Complex.I + (e : ℂ) * omega := by
  rw [Zomega.toComplex_decomp, omega_sub_omega_cube, omega_add_omega_cube, omega_eq_sqrt2_half]
  simp only [rectangularGridPoint, Zsqrt2.toComplex]
  push_cast
  ring

/-- The second embedding negates the cyclotomic offset and conjugates both coordinates. -/
theorem rectangular_grid_point_bullet (e : ℤ) (x y : Zsqrt2) :
    (rectangularGridPoint e x y).bullet.toComplex =
      x.bullet.toComplex + y.bullet.toComplex * Complex.I - (e : ℂ) * omega := by
  have h : (rectangularGridPoint e x y).bullet = rectangularGridPoint (-e) x.bullet y.bullet := by
    simp only [rectangularGridPoint, Zomega.bullet, Zsqrt2.bullet, Zomega.mk.injEq]
    exact ⟨by omega, trivial, by omega, trivial⟩
  rw [h, rectangular_grid_point_complex, Int.cast_neg]
  ring

/-- Every cyclotomic coefficient vector belongs to one of the two cosets. -/
theorem rectangular_grid_point_cases (u : Zomega) :
    ∃ x y : Zsqrt2, u = rectangularGridPoint 0 x y ∨ u = rectangularGridPoint 1 x y := by
  obtain ⟨a, b, c, d⟩ := u
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Int.even_or_odd (c - a)
  · refine ⟨⟨d, m⟩, ⟨b, a + m⟩, Or.inl ?_⟩
    simp only [rectangularGridPoint, Zomega.mk.injEq]
    exact ⟨by omega, trivial, by omega, trivial⟩
  · refine ⟨⟨d, m⟩, ⟨b, a + m⟩, Or.inr ?_⟩
    simp only [rectangularGridPoint, Zomega.mk.injEq]
    exact ⟨by omega, trivial, by omega, trivial⟩

/-- The two cosets have disjoint coefficient images by the parity of `c - a`. -/
theorem rectangular_grid_cosets_disjoint (x y x' y' : Zsqrt2) :
    rectangularGridPoint 0 x y ≠ rectangularGridPoint 1 x' y' := by
  simp only [rectangularGridPoint, ne_eq, Zomega.mk.injEq]
  omega

/-- Membership factors into the two interval problems, with opposite offsets
in the two real embeddings. -/
theorem rectangular_grid_point_iff (A B : GridRectangle) (e : ℤ) (x y : Zsqrt2) :
    TwoDimGridProblem A.points B.points (rectangularGridPoint e x y) ↔
      let A' := A.translate (-(e : ℝ) * (Real.sqrt 2 / 2))
      let B' := B.translate ((e : ℝ) * (Real.sqrt 2 / 2))
      OneDimGridProblem (Set.Icc A'.xmin A'.xmax) (Set.Icc B'.xmin B'.xmax) x ∧
        OneDimGridProblem (Set.Icc A'.ymin A'.ymax) (Set.Icc B'.ymin B'.ymax) y := by
  simp only [TwoDimGridProblem, GridRectangle.points, rectangular_grid_point_complex,
    rectangular_grid_point_bullet, Zsqrt2.toComplex_eq, omega_eq_sqrt2_half,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul,
    zero_add, add_zero, sub_zero, mul_one, one_mul, Set.mem_ofPred_eq, GridRectangle.translate,
    OneDimGridProblem, Set.mem_Icc, neg_mul]
  constructor
  · rintro ⟨⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩, ⟨⟨hx₂, hx₃⟩, ⟨hy₂, hy₃⟩⟩⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · rintro ⟨⟨⟨hx₀, hx₁⟩, ⟨hx₂, hx₃⟩⟩, ⟨⟨hy₀, hy₁⟩, ⟨hy₂, hy₃⟩⟩⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Enumerate an explicit finite coefficient box and keep the points in both intervals. -/
def intervalGridPoints (x₀ x₁ y₀ y₁ : ℝ) : Finset Zsqrt2 :=
  let box := (Finset.Icc ⌈(x₀ + y₀) / 2⌉ ⌊(x₁ + y₁) / 2⌋).product
    (Finset.Icc ⌈(x₀ - y₁) / (2 * Real.sqrt 2)⌉ ⌊(x₁ - y₀) / (2 * Real.sqrt 2)⌋)
  (box.image (fun p => (⟨p.1, p.2⟩ : Zsqrt2))).filter
    (OneDimGridProblem (Set.Icc x₀ x₁) (Set.Icc y₀ y₁))

/-- The filtered coefficient box enumerates exactly the one-dimensional solutions. -/
theorem mem_interval_grid_points (x₀ x₁ y₀ y₁ : ℝ) (x : Zsqrt2) :
    x ∈ intervalGridPoints x₀ x₁ y₀ y₁ ↔
      OneDimGridProblem (Set.Icc x₀ x₁) (Set.Icc y₀ y₁) x := by
  simp only [intervalGridPoints, Finset.mem_filter, Finset.mem_image, Finset.product_eq_sprod,
    Finset.mem_product]
  exact ⟨And.right, fun hx => by
    obtain ⟨ha, hb⟩ := intervalCoords x₀ x₁ y₀ y₁ x hx
    exact ⟨⟨(x.a, x.b), ⟨Int.cast_mem_Icc_iff.mp ha, Int.cast_mem_Icc_iff.mp hb⟩,
      by cases x; rfl⟩, hx⟩⟩

/-- The finite Cartesian product of two interval solution sets for one coset. -/
def rectangleCosetGrid (A B : GridRectangle) (e : ℤ) : Finset Zomega :=
  let A' := A.translate (-(e : ℝ) * (Real.sqrt 2 / 2))
  let B' := B.translate ((e : ℝ) * (Real.sqrt 2 / 2))
  ((intervalGridPoints A'.xmin A'.xmax B'.xmin B'.xmax).product
    (intervalGridPoints A'.ymin A'.ymax B'.ymin B'.ymax)).image
    (fun p => rectangularGridPoint e p.1 p.2)

/-- A coset product contains precisely the valid encoded points of that coset. -/
theorem mem_rectangle_coset_grid (A B : GridRectangle) (e : ℤ) (u : Zomega) :
    u ∈ rectangleCosetGrid A B e ↔
      (∃ x y : Zsqrt2, rectangularGridPoint e x y = u) ∧ TwoDimGridProblem A.points B.points u := by
  simp only [rectangleCosetGrid, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product,
    mem_interval_grid_points]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact ⟨⟨x, y, rfl⟩, (rectangular_grid_point_iff A B e x y).mpr h⟩
  · rintro ⟨⟨x, y, rfl⟩, h⟩
    exact ⟨(x, y), (rectangular_grid_point_iff A B e x y).mp h, rfl⟩

/-- The two finite coset products contain no points in common. -/
theorem rectangle_coset_grids_disjoint (A B : GridRectangle) :
    Disjoint (rectangleCosetGrid A B 0) (rectangleCosetGrid A B 1) := by
  refine Finset.disjoint_left.mpr fun u hu₀ hu₁ => ?_
  obtain ⟨⟨x, y, h₀⟩, _⟩ := (mem_rectangle_coset_grid A B 0 u).mp hu₀
  obtain ⟨⟨x', y', h₁⟩, _⟩ := (mem_rectangle_coset_grid A B 1 u).mp hu₁
  exact rectangular_grid_cosets_disjoint x y x' y' (h₀.trans h₁.symm)

/-- Enumerate both parity cosets for the rectangular grid of Lemma 5.6. -/
def rectangleGrid (A B : GridRectangle) : Finset Zomega :=
  rectangleCosetGrid A B 0 ∪ rectangleCosetGrid A B 1

/-- The two-coset enumeration is sound and complete for the original grid problem. -/
theorem mem_rectangle_grid (A B : GridRectangle) (u : Zomega) :
    u ∈ rectangleGrid A B ↔ TwoDimGridProblem A.points B.points u := by
  simp only [rectangleGrid, Finset.mem_union, mem_rectangle_coset_grid]
  constructor
  · exact fun h => h.elim And.right And.right
  · intro h
    obtain ⟨x, y, hx | hx⟩ := rectangular_grid_point_cases u
    · exact Or.inl ⟨⟨x, y, hx.symm⟩, h⟩
    · exact Or.inr ⟨⟨x, y, hx.symm⟩, h⟩

end Qatlib.Papers.AncilFreeClfT14.MainResults
