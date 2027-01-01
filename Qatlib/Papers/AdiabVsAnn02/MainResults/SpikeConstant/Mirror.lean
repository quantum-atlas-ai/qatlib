/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Reflection
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of odd test functions around the half-integer center

Reflection pairs the m layers below m with the next m layers. All
remaining layers are on the nonnegative side of the comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Twice the displacement from the half-integer reflection center. -/
def mirror (m w : ℕ) := 2*((w:ℝ)-m)+1

private theorem split (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (4*m+1), f i) =
      (∑ i ∈ range m, (f (m-1-i) + f (m+i))) +
        ∑ i ∈ range (2*m+1), f (m+(m+i)) := by
  rw [sum_add_distrib,sum_range_reflect]
  rw [show 4*m+1=m+(m+(2*m+1)) by omega,sum_range_add,add_assoc,
    sum_range_add (fun i => f (m+i))]

/-- An arbitrary odd function nonnegative on the right has nonnegative
expectation on the reflected binomial coordinate. -/
theorem odd_nonnegative (m : ℕ) (g : ℝ → ℝ) (ho : ∀ x, g (-x) = -g x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) :
    0 ≤ average (4*m) (1/4) (fun w => g (mirror m w)) := by
  rw [average,split]
  apply add_nonneg
  · refine sum_nonneg fun i hi => ?_
    have h := mem_range.mp hi
    have hl : mirror m (m-1-i) = -(2*(i:ℝ)+1) := by
      rw [mirror,Nat.cast_sub (show i ≤ m-1 by omega),Nat.cast_sub (show 1 ≤ m by omega)]
      push_cast
      ring
    have hr : mirror m (m+i) = 2*(i:ℝ)+1 := by
      rw [mirror,Nat.cast_add]
      ring
    rw [hl,hr,ho,mul_neg,neg_add_eq_sub]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (reflected h) (hp _ (by positivity)))
  · refine sum_nonneg fun i hi => ?_
    have h := mem_range.mp hi
    refine mul_nonneg (mass_pos quarter (by omega)).le (hp _ ?_)
    unfold mirror
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) m]

/-- Exact mean of the reflected coordinate. -/
theorem mirror_mean (m : ℕ) : average (4*m) (1/4) (mirror m) = 1 := by
  have he (i : ℕ) : mass (4*m) (1/4) i * mirror m i =
      2*(mass (4*m) (1/4) i*i) + (1-2*m)*(mass (4*m) (1/4) i) := by
    unfold mirror
    ring
  simp only [average,he,sum_add_distrib,← mul_sum,Coherent.first,total]
  push_cast
  ring

/-- Its third moment is linear in the number of bits. -/
theorem mirror_cube (m : ℕ) :
    average (4*m) (1/4) (fun w => mirror m w ^ 3) = 12*m+1 := by
  let z := 1-2*(m:ℝ)
  have he (i : ℕ) : mass (4*m) (1/4) i * mirror m i ^ 3 =
      8*(mass (4*m) (1/4) i * (i*(((i:ℝ)-1)*((i:ℝ)-2)))) +
      (24+12*z)*(mass (4*m) (1/4) i * (i*((i:ℝ)-1))) +
      (8+12*z+6*z^2)*(mass (4*m) (1/4) i*i) + z^3*mass (4*m) (1/4) i := by
    unfold mirror z
    ring
  simp only [average,he,sum_add_distrib,← mul_sum,Coherent.third,Coherent.second,
    Coherent.first,total]
  unfold z
  push_cast
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
