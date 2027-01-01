/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalHard
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.ClassicalDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The classical lower bound on the library's adaptive query trees

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs

/-- Translate a Boolean membership tree with an item at each leaf. -/
def translate : QueryTree I Bool I → Degree.Tree I
  | .leaf i => .emit i
  | .ask i next => .test i (translate (next false)) (translate (next true))

omit [DecidableEq I] in
/-- The counted depth is the library's worst-case query depth. -/
theorem depth_eq (w : QueryTree I Bool I) : tests (translate w) = depth w := by
  induction w with
  | leaf i => rfl
  | ask i next ih =>
    rw [translate,tests,depth,ih,ih]
    congr 1
    apply le_antisymm
    · exact max_le (Finset.le_sup (f:=fun b => depth (next b)) (Finset.mem_univ false))
        (Finset.le_sup (f:=fun b => depth (next b)) (Finset.mem_univ true))
    · apply Finset.sup_le
      intro x _
      cases x <;> simp

/-- Execution agrees pointwise, with no condition on which items are marked. -/
theorem returned_eq (T : Finset I) (w : QueryTree I Bool I) :
    returned T (translate w) = (run (marking T) w).1 := by
  induction w with
  | leaf i => rfl
  | ask i next ih =>
    rw [translate,returned,run]
    by_cases h : i ∈ T <;> simp [marking,h,ih]

variable [Fintype I] [Fintype J]

/-- Bound directly on the standard execution and its independent random seed. -/
theorem query_tree (p : J → ℝ) (w : J → QueryTree I Bool I)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (hw : ∀ j, depth (w j) ≤ q) :
    ∃ T : Finset I, 0 < fraction T ∧ fraction T ≤ ((q+1:ℕ):ℝ)/Fintype.card I ∧
      fraction T^(q+1) ≤ (3*((q+1:ℕ):ℝ))^(q+1) *
        ∑ j, p j * (if (run (marking T) (w j)).1 ∈ T then 1 else 0) := by
  have hc := classical_lower p (fun j => translate (w j)) hp hs
    (fun j => (depth_eq (w j)).trans_le (hw j))
  simpa only [risk,returned_eq] using hc

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
