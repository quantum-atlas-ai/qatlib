/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.EndEvent
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Ansatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Neighbor counts with one extra Hamming layer

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace EndBand

variable {x y z : Bits n} {q r d μ : ℝ}


/-- Scrambled membership in the enlarged set. -/
theorem widened_cost (π : Equiv.Perm (Bits n)) (q : ℝ) (x : Bits n) :
    π.symm x ∈ widened n q ↔ cost π x ≤ n*q+1 := by simp [widened,cost]

/-- A point in the enlarged set has no low neighbor on the good event. -/
theorem clean (h : ¬defective q π) (hx : cost π x ≤ n*q+1) :
    closeBits (cheap n q) π x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have he := (cheap_cost π (turn i x) q).mp ((Finset.mem_filter.mp hi).2)
  apply h
  left
  refine ⟨x,{i},by simp,(widened_cost _ _ _).mpr hx,?_⟩
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  exact (widened_cost _ _ _).mpr (by linarith)

/-- All the remaining vertices have at most one low neighbor. -/
theorem low_count (h : ¬defective q π) (x : Bits n) :
    (closeBits (cheap n q) π x).card ≤ 1 :=
  Nat.le_of_lt_succ (few_neighbors (k := 2) (M := cheap n q)
    (fun w => h (Or.inr w)) x)

/-- The row sum on the enlarged set is exactly n for the positive extension. -/
theorem clean_sum (h : ¬defective q π) (hx : cost π x ≤ n*q+1) (r : ℝ) :
    (∑ i, test (cheap n q) π r 1 (turn i x)) = (n:ℝ) := by
  rw [test_sum,clean h hx]
  simp

/-- The large-row bound away from the enlarged set only pays one large amplitude. -/
theorem far_sum (h : ¬defective q π) (x : Bits n) (hr : 0 ≤ r) :
    (∑ i, test (cheap n q) π r 1 (turn i x)) ≤ n+r := by
  have he := test_sum_le (cheap n q) π hr zero_le_one x
    (show ((closeBits (cheap n q) π x).card:ℝ) ≤ 1 by exact_mod_cast low_count h x)
  simpa using he

end EndBand

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
