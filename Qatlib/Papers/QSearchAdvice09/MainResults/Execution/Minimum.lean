/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Scan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact classical minimum with a unique marked label

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Deterministic
variable {n : ℕ}

/-- Cost of the actual path on every singleton. -/
def charge (p : Fin n → ℝ) (t : Tree n) :=
  average p (fun x => ((run t (some x)).2 : ℝ))

/-- Achievable deterministic average query costs, allowing inference
from the promise in Section 1. -/
def costs (p : Fin n → ℝ) : Set ℝ := {r | ∃ t : Tree n, Valid t ∧ charge p t = r}

/-- Infimum over valid classical decision trees. -/
def optimum (p : Fin n → ℝ) := sInf (costs p)

/-- Testing all the way through the last label realizes the displayed
expression of Eq. (1). -/
theorem testing (p : Fin (n+1) → ℝ) :
    charge p (scan n true n) = classicalAverageQueries p := by
  simp [charge,average,scan_test,classicalAverageQueries]

/-- The only saving in allowing the last position to be inferred is
its probability weight. -/
theorem saving (p : Fin (n+1) → ℝ) :
    average p (fun i => rankCost i) = classicalAverageQueries p - p (Fin.last n) := by
  have hh (i : Fin (n+1)) :
      (rankCost i : ℝ) = i.val+1 - if i = Fin.last n then (1:ℝ) else 0 := by
    by_cases h : i = Fin.last n
    · simp [h,rankCost]
    · have hi : i.val+1 ≤ n := by
        have ht : i.val ≠ n := fun h' => h (Fin.ext (by simpa using h'))
        omega
      simp [rankCost,h,min_eq_left hi]
  simp [average,hh,mul_sub,sum_sub_distrib,classicalAverageQueries]

/-- For a sorted distribution the corrected value is an attained
minimum over valid decision trees. -/
theorem least {p : Fin (n+1) → ℝ} (hp : IsProbDist (n+1) p) (ho : Antitone p) :
    IsLeast (costs p) (classicalAverageQueries p - p (Fin.last n)) := by
  rw [← saving]
  constructor
  · refine ⟨scan n false n,scan_valid n false,?_⟩
    simp [charge,scan_infer]
  · rintro r ⟨t,ht,rfl⟩
    exact lower ht hp ho

/-- Exact deterministic optimum in the unique-mark model. -/
theorem optimum_eq {p : Fin (n+1) → ℝ} (hp : IsProbDist (n+1) p) (ho : Antitone p) :
    optimum p = classicalAverageQueries p - p (Fin.last n) :=
  (least hp ho).csInf_eq

/-- A finite random choice of valid strategies cannot improve the optimum. -/
theorem mixture {R : Type} [Fintype R] {p : Fin (n+1) → ℝ}
    (hp : IsProbDist (n+1) p) (ho : Antitone p)
    (t : R → Tree (n+1)) (ht : ∀ r, Valid (t r))
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hs : ∑ r, w r = 1) :
    optimum p ≤ ∑ r, w r * charge p (t r) := by
  rw [optimum_eq hp ho,← saving]
  calc
    _ = ∑ r, w r * average p (fun i => rankCost i) := by rw [← sum_mul,hs,one_mul]
    _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (lower (ht r) hp ho) (hw r)

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
