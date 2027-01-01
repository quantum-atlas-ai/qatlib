/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Averages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite layer estimate for the mean of two independent readouts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The partial step function with mesh two dominates the clipped
value, regardless of whether the sample is integral. -/
theorem cover (a x : ℝ) (n : ℕ) :
    min x (a + 2 * n) ≤
      a + ∑ j ∈ range n, 2 * (if a + 2 * (j:ℝ) < x then (1:ℝ) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    by_cases h : a + 2 * (n:ℝ) < x
    · rw [ite_eq_left h, ← add_assoc]
      rw [min_eq_right h.le] at ih
      exact (min_le_right _ _).trans (by linarith only [ih])
    · rw [ite_eq_right h, mul_zero, add_zero]
      rw [min_eq_left (le_of_not_gt h)] at ih
      exact (min_le_left _ _).trans ih

/-- The finite sum of the telescoping comparison terms is at most one. -/
theorem reciprocal_sum (n : ℕ) :
    ∑ j ∈ range n, (1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)) ≤ 1 := by
  have h : ∑ j ∈ range n, (1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)) =
      1 - 1 / ((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

/-- Bound the square of the failure probability at tail parameter
j+2 by the j-th term of a telescoping series. -/
theorem inverse_square (j : ℕ) :
    (1 / (2 * ((j:ℝ)+1)))^2 ≤ 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2) := by
  have hp : 0 < (j:ℝ) + 1 := by positivity
  have hq : 0 < (j:ℝ) + 2 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem layer_mean (p : FinDist X) (a : ℝ) (f : X → ℝ) (n : ℕ) :
    p.expect (fun x => ∑ j ∈ range n,
        2 * (if a + 2 * (j:ℝ) < f x then (1:ℝ) else 0)) =
      2 * ∑ j ∈ range n, chance p (fun x => a + 2 * (j:ℝ) < f x) := by
  unfold FinDist.expect
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact (scale_average p 2 _).trans (congrArg (2 * ·) (of_indicator p _))

theorem finite_layers (p : FinDist X) (f : X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j : ℕ, chance p (fun x => a + 2 * (j:ℝ) < f x) ≤ (1 / (2 * ((j:ℝ)+1)))^2) :
    p.expect f ≤ a + 2 := by
  let n := ∑ x : X, ⌈f x⌉₊
  have bound (x : X) : f x ≤ a + 2 * n := by
    have hx : ⌈f x⌉₊ ≤ n := single_le_sum (f := fun y => ⌈f y⌉₊)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
    have hh : (⌈f x⌉₊:ℝ) ≤ n := by exact_mod_cast hx
    linarith only [Nat.le_ceil (f x),hh,ha,Nat.cast_nonneg (α:=ℝ) n]
  have sums : ∑ j ∈ range n, chance p (fun x => a + 2 * (j:ℝ) < f x) ≤ 1 :=
    (sum_le_sum (fun j _ => (h j).trans (inverse_square j))).trans (reciprocal_sum n)
  have hi := average_bound p (fun x => (min_eq_left (bound x)) ▸ cover a (f x) n)
  rw [combine, fixed_average, layer_mean] at hi
  linarith only [hi,sums]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
