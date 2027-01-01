/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Fourier
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite Hilbert inequality at any comparison cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

/-- The two sides of a cut admit the sharp constant π in the
reciprocal-gap estimate. This form uses the sum of squared norms. -/
theorem hilbert (u : Fin n → ℝ) (S T : Finset (Fin n))
    (h : ∀ i ∈ S, ∀ j ∈ T, i < j) :
    2 * (∑ i ∈ S, ∑ j ∈ T, u i*u j / (j.val-(i.val:ℝ))) ≤
      π * ((∑ i ∈ S, (u i)^2) + ∑ j ∈ T, (u j)^2) := by
  have he (U : Finset (Fin n)) : IntervalIntegrable (energy u U)
      MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold energy reSum imSum
    fun_prop
  have hc : IntervalIntegrable (fun x => 2 * cross u S T x)
      MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold cross reSum imSum
    fun_prop
  have hi := intervalIntegral.integral_mono_on (by positivity : 0 ≤ 2*π) hc
    (((he S).add (he T)).const_mul π)
    (fun x hx => determinant (reSum u S x) (imSum u S x) (reSum u T x) (imSum u T x) x hx)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (he S) (he T),cross_integral u S T h,
    energy_integral,energy_integral] at hi
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*π)).mp
  linarith only [hi]

/-- Only ordered pairs straddling one comparison address contribute to
the overlap change on that coordinate. -/
def cut (a : Fin n) (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≤ a ∧ a < j then u i*u j / (j.val-(i.val:ℝ)) else 0

/-- The estimate includes the right sentinel, where the sum vanishes. -/
theorem cut_bound (a : Fin n) (u : Fin n → ℝ) :
    2 * cut a u ≤ π * ∑ j, (u j)^2 := by
  let S := univ.filter (fun i => i ≤ a)
  let T := univ.filter (fun j => ¬ j ≤ a)
  have h : ∀ i ∈ S, ∀ j ∈ T, i < j :=
    fun _ hi _ hj => lt_of_le_of_lt (mem_filter.mp hi).2 (not_le.mp (mem_filter.mp hj).2)
  have hs : (∑ i ∈ S, (u i)^2) + ∑ j ∈ T, (u j)^2 = ∑ j, (u j)^2 :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hs]
  convert hilbert u S T h using 2
  unfold cut S T
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ a
  · simp only [hi,true_and,ite_true,sum_filter,not_le]
  · simp [hi]

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
