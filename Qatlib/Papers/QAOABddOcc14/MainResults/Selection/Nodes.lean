/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Derivative
public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Nodes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# All maximizers of the exact angle problem lie in a short candidate list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open Polynomial Polynomial.Chebyshev

open GridBound (width)
open Real (arccos cos)

/-- In the real-root model the list is the two endpoints and the
two inverse-cosine branches for each root, filtered to the interval. -/
def candidates (A : E3Instance n) (D : ℕ) : Finset ℝ :=
  let z := (critical A).roots.toFinset
  (insert (width D) (insert (-width D)
    (z.image arccos ∪ z.image (fun t => -arccos t)))).filter (fun g => |g| ≤ width D)

/-- The exact list has size bounded in D alone. -/
theorem candidate_count (hb : A.BoundedOccurrence D) :
    (candidates A D).card ≤ 6*D + 4 := by
  have hc := (Multiset.toFinset_card_le (critical A).roots).trans
    ((card_roots' _).trans (degree hb))
  unfold candidates
  refine (Finset.card_filter_le _ _).trans ?_
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le.trans hc) (Finset.card_image_le.trans hc)).trans
      (by omega))

private theorem inverse {γ : ℝ} (hd : 0 < D) (hg : |γ| ≤ width D) :
    arccos (cos γ) = |γ| := by
  have hl : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ D from hd))
  have hw : width D ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [← Real.cos_abs,Real.arccos_cos (abs_nonneg _)
    (hg.trans (hw.trans (by linarith [Real.two_le_pi])))]

/-- Every interior local maximizer of a nonempty instance is represented
by a real root of the critical polynomial. -/
theorem include_local (hm : 0 < A.numEquations) (hd : 0 < D) {γ : ℝ}
    (hg : |γ| ≤ width D) (hi : IsLocalMax (value A) γ) :
    γ ∈ candidates A D := by
  have hr := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (nonzero hm)).mpr
    (show (critical A).IsRoot (cos γ) from hi.hasDerivAt_eq_zero (derivative A γ)))
  have he := inverse hd hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_),hg⟩
  rcases le_total 0 γ with hp|hn
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cos γ,hr,he.trans (abs_of_nonneg hp)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨cos γ,hr,by rw [he,abs_of_nonpos hn,neg_neg]⟩)

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
