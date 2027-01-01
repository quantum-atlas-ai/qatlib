/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoherentState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binomial conditioning for the spike spectrum

The same binomial masses as in the coherent-state calculation
describe the comparison ground vector for the spike. We use the
two edge counts to condition off one physical bit.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Finset Coherent
variable {n w : ℕ} {p : ℝ}

/-- Expectation with respect to the squared comparison ground state. -/
def average (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :=
  ∑ w ∈ range (n+1), mass n p w * f w

/-- At every interior bias each physical layer has positive mass. -/
theorem mass_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (hw : w ≤ n) : 0 < mass n p w := by
  unfold mass
  have hc := Nat.choose_pos hw
  have hx := hp.1
  have hy := sub_pos.mpr hp.2
  positivity

/-- Weighting a layer by its number of occupied sites removes one
occupied coordinate from the binomial count. -/
theorem occupied (n w : ℕ) (p : ℝ) :
    mass (n+1) p (w+1)*((w:ℝ)+1) = ((n:ℝ)+1)*p*mass n p w := by
  have hc := congrArg (fun k : ℕ => (k:ℝ)) (Nat.add_one_mul_choose_eq n w)
  push_cast at hc
  rw [mass,mass,Nat.succ_sub_succ_eq_sub,pow_succ]
  calc
    _ = ((Nat.choose (n+1) (w+1):ℝ)*((w:ℝ)+1)) * (p^w*p*(1-p)^(n-w)) := by ring
    _ = _ := by rw [← hc]; ring

/-- Counting the unoccupied sites instead removes a zero bit. -/
theorem vacant (hw : w ≤ n) (p : ℝ) :
    mass (n+1) p w*((n:ℝ)+1-w) = ((n:ℝ)+1)*(1-p)*mass n p w := by
  have hc := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_mul_succ_eq n w)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : w ≤ n+1)] at hc
  push_cast at hc
  rw [mass,mass,show n+1-w = n-w+1 by omega,pow_succ (1-p)]
  calc
    _ = ((Nat.choose (n+1) w:ℝ)*((n:ℝ)+1-w))*(p^w*(1-p)^(n-w)*(1-p)) := by ring
    _ = _ := by rw [← hc]; ring

/-- A distinguished occupied coordinate contributes a shifted test. -/
theorem occupied_average (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (n+1) p (fun w => (w:ℝ)*f w) =
      ((n:ℝ)+1)*p*average n p (fun w => f (w+1)) := by
  simp only [average]
  rw [sum_range_succ',Nat.cast_zero,zero_mul,mul_zero,add_zero,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_add,Nat.cast_one,← mul_assoc,
    occupied,← mul_assoc]

/-- A distinguished vacancy leaves the test argument unchanged. -/
theorem vacant_average (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (n+1) p (fun w => ((n:ℝ)+1-w)*f w) =
      ((n:ℝ)+1)*(1-p)*average n p f := by
  simp only [average]
  rw [sum_range_succ,Nat.cast_add,Nat.cast_one,sub_self,zero_mul,mul_zero,add_zero,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← mul_assoc,vacant (Nat.le_of_lt_succ (mem_range.mp hw)),← mul_assoc]

/-- Conditioning on one bit expresses a binomial expectation with
one extra site as the sum of the two possible successor terms. -/
theorem condition (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (n+1) p f = (1-p)*average n p f+p*average n p (fun w => f (w+1)) := by
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  rw [mul_add,← mul_assoc,← mul_assoc,← vacant_average,← occupied_average]
  unfold average
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The square of the mean is at most the second moment. -/
theorem mean_square (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    average n p f ^ 2 ≤ average n p (fun w => f w ^ 2) := by
  let a := average n p f
  have h (w : ℕ) (hw : w ∈ range (n+1)) :
      2*a*(mass n p w*f w) ≤ mass n p w*f w^2+a^2*mass n p w := by
    have he := mul_nonneg (mass_pos hp (Nat.le_of_lt_succ (mem_range.mp hw))).le
      (sq_nonneg (f w-a))
    linarith only [he]
  have hs := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum,total,mul_one] at hs
  change 2*a*a ≤ average n p (fun w => f w^2)+a^2 at hs
  change a^2 ≤ _
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
