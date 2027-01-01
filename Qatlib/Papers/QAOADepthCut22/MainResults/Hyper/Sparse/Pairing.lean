/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Occupancy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Only matching collision pairs contribute

The diagonal is excluded from the centered count. Two distinct pairs
sharing one coordinate still have zero covariance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- A centered ordered-pair count with diagonal entries set to zero. -/
def contrast (x : I → V) (z : I × I) := if z.1 = z.2 then 0 else pair x z.1 z.2

omit [Fintype I] [Nonempty V] [DecidableEq V] in
/-- The count is symmetric under reversal of the ordered pair. -/
theorem reverse (x : I → V) (z : I × I) : contrast x z.swap = contrast x z := by
  by_cases h : z.1 = z.2
  · simp [contrast,h]
  · simp [contrast,h,Ne.symm h,pair_comm x z.2 z.1]

/-- The square of one centered test has mean at most 1/n. -/
theorem pair_second {i j : I} (h : i ≠ j) :
    (𝔼 x : I → V, pair x i j ^ 2) ≤ 1 / (Fintype.card V : ℝ) := by
  let c := 1 / (Fintype.card V : ℝ)
  have hm : (𝔼 x : I → V, pair x i j) = 0 := by
    simpa only [mul_one] using kill h (fun _ : I → V => 1) (fun _ _ => rfl)
  have he (x : I → V) :
      pair x i j ^ 2 = (1-2*c) * pair x i j + (c-c^2) := by
    unfold pair c
    by_cases hx : x i = x j
    · rw [flag_one hx]
      ring
    · rw [flag_zero hx]
      ring
  simp_rw [he]
  rw [Finset.expect_add_distrib,← Finset.mul_expect,hm,Fintype.expect_const,mul_zero,zero_add]
  exact sub_le_self _ (sq_nonneg c)

/-- The two possible orderings of a fixed pair contribute at most
the same second-moment bound. -/
theorem matching (z w : I × I) (h : w = z ∨ w = z.swap) :
    (𝔼 x : I → V, contrast x z * contrast x w) ≤ 1 / (Fintype.card V : ℝ) := by
  have he (x : I → V) : contrast x w = contrast x z := by
    rcases h with rfl|rfl
    · rfl
    · exact reverse x _
  simp_rw [he,← sq]
  by_cases h : z.1 = z.2
  · simp [contrast,h]
  · simpa only [contrast,ite_eq_right h] using pair_second (V := V) h

private theorem absent {i j : I} (h : i ≠ j) (z : I × I)
    (hi : i ≠ z.1) (hj : i ≠ z.2) :
    (𝔼 x : I → V, pair x i j * contrast x z) = 0 := by
  refine kill h _ fun x v => ?_
  simp only [contrast,pair,Function.update_of_ne (Ne.symm hi),Function.update_of_ne (Ne.symm hj)]

/-- Even though two collision tests may share a site draw, their
covariance vanishes unless they are the same unordered pair. -/
theorem unrelated (z w : I × I) (h : w ≠ z) (h' : w ≠ z.swap) :
    (𝔼 x : I → V, contrast x z * contrast x w) = 0 := by
  by_cases hz : z.1 = z.2
  · simp [contrast,hz]
  have hfree : (z.1 ≠ w.1 ∧ z.1 ≠ w.2) ∨ (z.2 ≠ w.1 ∧ z.2 ≠ w.2) := by
    by_contra! hh
    by_cases h₁ : z.1 = w.1
    · have h₂ := hh.2 (fun hh' => hz (h₁.trans hh'.symm))
      exact h (Prod.ext h₁.symm h₂.symm)
    · have ha := hh.1 h₁
      by_cases h₂ : z.2 = w.1
      · exact h' (Prod.ext h₂.symm ha.symm)
      · exact hz (ha.trans (hh.2 h₂).symm)
  have he (x : I → V) : contrast x z = pair x z.1 z.2 := ite_eq_right hz
  simp_rw [he]
  rcases hfree with hfree|hfree
  · exact absent hz w hfree.1 hfree.2
  · simp_rw [pair_comm _ z.1 z.2]
    exact absent (Ne.symm hz) w hfree.1 hfree.2

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
