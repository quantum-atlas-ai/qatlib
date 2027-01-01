/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Sign
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Paired subdivisions of the compact cosine interval

Each pair of open cells agrees on every sign, and the breakpoints agree
separately. Internal breakpoints are required to be genuine roots of a
polynomial retained by the projection.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Set

/-- Every interior point on either side gives matching data. -/
def Across (F : ℝ → ℝ → Prop) (a b c d : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, F x y

/-- Closed paired cells, with a predicate certifying each internal cut. -/
inductive Cells (F R : ℝ → ℝ → Prop) : ℝ → ℝ → ℝ → ℝ → Prop where
  /-- One open interval per side, with separately matched endpoints. -/
  | one {a b c d} (ab : a < b) (cd : c < d) (left : F a c) (right : F b d)
      (inside : Across F a b c d) : Cells F R a b c d
  /-- Join two matched subdivisions at a certified interior cut. -/
  | join {a b c d x y} (cut : R x y)
      (left : Cells F R a x c y) (right : Cells F R x b y d) : Cells F R a b c d

namespace Cells

variable {F R : ℝ → ℝ → Prop} {a b c d x y : ℝ}

/-- Both paired intervals have strictly ordered endpoints. -/
theorem ordered (h : Cells F R a b c d) : a < b ∧ c < d := by
  induction h with
  | one ab cd _ _ _ => exact ⟨ab, cd⟩
  | join _ _ _ hl hr => exact ⟨hl.1.trans hr.1, hl.2.trans hr.2⟩

/-- The paired outer endpoints satisfy the matching predicate. -/
theorem ends (h : Cells F R a b c d) : F a c ∧ F b d := by
  induction h with
  | one _ _ l r _ => exact ⟨l, r⟩
  | join _ _ _ hl hr => exact ⟨hl.1, hr.2⟩

/-- A witness in the left interval can be transferred to the right. -/
theorem transfer (h : Cells F R a b c d) (hx : x ∈ Icc a b) :
    ∃ y ∈ Icc c d, F x y := by
  induction h with
  | @one a b c d ab cd l r i =>
    rcases hx.1.eq_or_lt with e|hl
    · exact ⟨c, left_mem_Icc.mpr cd.le, e ▸ l⟩
    rcases hx.2.eq_or_lt with e|hr
    · exact ⟨d, right_mem_Icc.mpr cd.le, e.symm ▸ r⟩
    obtain ⟨y, hy⟩ := exists_between cd
    exact ⟨y, ⟨hy.1.le, hy.2.le⟩, i x ⟨hl, hr⟩ y hy⟩
  | @join a b c d w z _ hl hr il ir =>
    rcases le_total x w with h|h
    · obtain ⟨y, hy, fy⟩ := il ⟨hx.1, h⟩
      exact ⟨y, ⟨hy.1, hy.2.trans hr.ordered.2.le⟩, fy⟩
    obtain ⟨y, hy, fy⟩ := ir ⟨h, hx.2⟩
    exact ⟨y, ⟨hl.ordered.2.le.trans hy.1, hy.2⟩, fy⟩

/-- Reverse the matching, including the marked cuts. -/
theorem reverse (h : Cells F R a b c d) : Cells (flip F) (flip R) c d a b := by
  induction h with
  | one ab cd l r i => exact .one cd ab l r (fun y hy x hx => i x hx y hy)
  | join k _ _ il ir => exact .join k il ir

/-- A local rule for suppressing an unmarked cut between adjacent cells. -/
def SmoothAt (F R : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  ∀ {a b c d : ℝ}, a < x → x < b → c < y → y < d →
    F x y → ¬ R x y → Across F a x c y → Across F x b y d → Across F a b c d

/-- The suppression rule is valid at any potential joint. -/
def Smooth (F R : ℝ → ℝ → Prop) : Prop :=
  ∀ {x y}, SmoothAt F R x y

private theorem paste_one (smooth : SmoothAt F R x y)
    (h : Cells F R a x c y) (xb : x < b) (yd : y < d)
    (r : F b d) (i : Across F x b y d) : Cells F R a b c d := by
  induction h with
  | @one a x c y ax cy l k j =>
    by_cases t : R x y
    · exact .join t (.one ax cy l k j) (.one xb yd k r i)
    exact .one (ax.trans xb) (cy.trans yd) l r (smooth ax xb cy yd k t j i)
  | join k l _ _ ir => exact .join k l (ir smooth xb yd i)

/-- Align two adjacent subdivisions even if their common breakpoint is
no longer a root of any retained polynomial. -/
theorem paste (smooth : SmoothAt F R x y) (l : Cells F R a x c y)
    (r : Cells F R x b y d) : Cells F R a b c d := by
  induction r with
  | one xb yd _ h i => exact paste_one smooth l xb yd h i
  | join k _ r il _ => exact .join k (il smooth l) r

/-- Project to fewer tests, automatically fusing any redundant cuts. -/
theorem project {G T : ℝ → ℝ → Prop} (h : Cells F R a b c d)
    (sub : ∀ x y, F x y → G x y) (smooth : Smooth G T) : Cells G T a b c d := by
  induction h with
  | one ab cd l r i =>
    exact .one ab cd (sub _ _ l) (sub _ _ r) fun x hx y hy => sub x y (i x hx y hy)
  | join _ _ _ il ir => exact paste smooth il ir

end Cells

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
