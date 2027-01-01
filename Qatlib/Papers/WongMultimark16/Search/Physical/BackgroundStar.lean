/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Truncation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Background modes of the retained Hamiltonians

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

variable {ι : Type} [Fintype ι]

/-- One central class with diagonal −g and a family of leaves. -/
def star (g : ℝ) (r : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun i j => match i,j with
  | none,none => -g
  | some l,none | none,some l => -r l
  | some _,some _ => 0

/-- The central coordinate is fixed to one. -/
def spokes (r : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => 1
  | some l => -r l / t

/-- Each of the retained background blocks has this eigenvector. -/
theorem star_mode (r : ι → ℝ) (ht : t ≠ 0)
    (he : t^2+g*t = ∑ l, (r l)^2) :
    spokes r t ≠ 0 ∧ star g r *ᵥ spokes r t = t • spokes r t := by
  refine ⟨fun h => one_ne_zero (congrFun h none : (1:ℝ) = 0),?_⟩
  funext i
  cases i with
  | none =>
    simp [star,spokes,mulVec,dotProduct,Fintype.sum_option,← mul_div_assoc,← sq,
      ← Finset.sum_div,← he]
    field_simp
    ring
  | some l =>
    simp [star,spokes,mulVec,dotProduct,Fintype.sum_option]
    field_simp

/-- The formula used for Eu is the eigenvalue of the star, for the
given squared coupling sum. -/
theorem background_mode (r : ι → ℝ) (hd : 0 < d) (hx : 0 < x)
    (hr : ∑ l, (r l)^2 = d*(rate d x)^2*x) :
    let t := backgroundRoot d x
    spokes r t ≠ 0 ∧ star (rate d x) r *ᵥ spokes r t = t • spokes r t := by
  apply star_mode
  · have h := rate_pos d x
    unfold backgroundRoot
    exact ne_of_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h)
      (by positivity)) (by norm_num))
  · rw [hr]
    exact sub_eq_zero.mp (background_zero hd hx)

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
