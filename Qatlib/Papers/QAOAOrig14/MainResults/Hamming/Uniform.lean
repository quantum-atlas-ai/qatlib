/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Average
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second moment of the spectator spin sum

In a uniform input string each bit flip preserves the law. The
off-diagonal pairs of distinct spins have zero expectation. This
gives the exact variance needed for the one-layer weight estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)
open OneStep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The real uniform expectation on the input product register. -/
def average (f : (V → Bool) → ℝ) := ∑ x, ‖plus V x‖^2 * f x

/-- Compatibility with the complex uniform average of the circuit. -/
theorem average_coe (f : (V → Bool) → ℝ) :
    (average f : ℂ) = avg (fun x => (f x : ℂ)) := by
  simp only [average,avg,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.star_def,Complex.conj_mul']

/-- Real part of a complex uniform average. -/
theorem real_average (f : (V → Bool) → ℂ) :
    (avg f).re = average (fun x => (f x).re) := by
  rw [avg,average,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]

/-- The input mass sums to one. -/
theorem average_one : average (V := V) (fun _ => 1) = 1 := by
  apply Complex.ofReal_inj.mp
  simp only [average_coe,avg_const]

/-- A pointwise upper bound transfers to the uniform average. -/
theorem average_le {f g : (V → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)

/-- Real constants factor out of the uniform expectation. -/
theorem average_mul (c : ℝ) (f : (V → Bool) → ℝ) :
    average (fun x => c * f x) = c * average f := by
  simp only [average,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Averaging a sum of diagonal observables. -/
theorem average_sum {I : Type} (s : Finset I) (f : I → (V → Bool) → ℝ) :
    average (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, average (f i) := by
  simp only [average,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Orthogonality of the coordinate spins under the true input weights. -/
theorem average_pair (i j : V) :
    average (fun x => spin (x i) * spin (x j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have hs (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]
    simp only [hs,average_one,ite_true]
  · rw [ite_eq_right h]
    apply Complex.ofReal_inj.mp
    rw [average_coe,Complex.ofReal_zero,← avg_const (V := V) 0]
    apply by_toggle i
    intro x
    have ht : toggle i x j = x j := by simp [toggle,Ne.symm h]
    have hh : spin (toggle i x i) = -spin (x i) := by cases he : x i <;> simp [toggle,spin,he]
    rw [ht,hh]
    push_cast
    ring

/-- Exact second moment of the sum over any set of spectator sites. -/
theorem second_moment (s : Finset V) :
    average (fun x => (∑ i ∈ s, spin (x i))^2) = s.card := by
  have he (x : V → Bool) :
      (∑ i ∈ s, spin (x i))^2 = ∑ i ∈ s, ∑ j ∈ s, spin (x i) * spin (x j) := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [he]
  rw [average_sum s (fun i x => ∑ j ∈ s, spin (x i) * spin (x j))]
  apply Eq.trans _ (show (∑ _i ∈ s, (1:ℝ)) = s.card by simp)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [average_sum s (fun j x => spin (x i) * spin (x j))]
  simp [average_pair,hi]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
