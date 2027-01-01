/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Splice
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite averages for the classical comparison

The two random inputs to the derivative estimate are a frozen
assignment and an independent sample of the predicate tables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy.Avg

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X Y : Type} [Fintype X] [Fintype Y] (L : FinDist X) (M : FinDist Y)

/-- Independent combination of two finite choices. -/
def joint : FinDist (X × Y) where
  prob z := L.prob z.1 * M.prob z.2
  nonneg z := mul_nonneg (L.nonneg _) (M.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,M.sum_one,mul_one,L.sum_one]

/-- Nested form of the combined expectation. -/
theorem nested (f : X × Y → ℝ) :
    (joint L M).expect f = L.expect fun x => M.expect fun y => f (x,y) := by
  rw [FinDist.expect,Fintype.sum_prod_type]
  simp only [joint,FinDist.expect,Finset.mul_sum,mul_assoc]

/-- Interchange two independent finite averages. -/
theorem swap (f : X → Y → ℝ) :
    L.expect (fun x => M.expect (f x)) = M.expect (fun y => L.expect fun x => f x y) := by
  simp only [FinDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Move a finite set of labels through an expectation. -/
theorem collect {I : Type} (s : Finset I) (f : I → X → ℝ) :
    L.expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L.expect (f i) := by
  simp only [FinDist.expect,Finset.mul_sum]
  exact Finset.sum_comm

/-- Comparison of two observations. -/
theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : L.expect f ≤ L.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (L.nonneg _)

/-- Constants may be averaged directly on every finite law. -/
theorem constant (a : ℝ) : L.expect (fun _ => a) = a := by
  rw [FinDist.expect,← Finset.sum_mul,L.sum_one,one_mul]

/-- Addition inside an expectation. -/
theorem add (f g : X → ℝ) :
    L.expect (fun x => f x + g x) = L.expect f + L.expect g := by
  simp only [FinDist.expect,mul_add,Finset.sum_add_distrib]

/-- Subtraction inside an expectation. -/
theorem sub (f g : X → ℝ) :
    L.expect (fun x => f x - g x) = L.expect f - L.expect g := by
  simp only [FinDist.expect,mul_sub,Finset.sum_sub_distrib]

/-- Scalar multiplication inside an expectation. -/
theorem mul (a : ℝ) (f : X → ℝ) :
    L.expect (fun x => a * f x) = a * L.expect f := by
  rw [FinDist.expect,FinDist.expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Qatlib.Papers.QAOACSP16.MainResults.Greedy.Avg
