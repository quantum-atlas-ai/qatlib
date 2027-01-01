/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Younes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two classical picks with or without replacement

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Finset
namespace ClassicalPick
variable {I : Type} [Fintype I] [DecidableEq I]

/-- U is the set of unmarked labels. The first label is queried, and
the second is returned without a query if the first was unmarked. -/
def miss (U : Finset I) (x y : I) : ℝ := if x ∈ U ∧ y ∈ U then 1 else 0

/-- Probability of two misses when the picks are independent. -/
def independent (U : Finset I) :=
  (∑ x, ∑ y, miss U x y)/(Fintype.card I:ℝ)^2

/-- Failure probability with a uniformly random ordered pair of distinct labels. -/
def fresh (U : Finset I) :=
  (∑ x, ∑ y, if x=y then 0 else miss U x y)/
    ((Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1))

private theorem indi (U : Finset I) (r : ℝ) :
    (∑ x, if x ∈ U then r else 0) = (U.card:ℝ)*r := by
  rw [← sum_filter]
  simp

/-- Exactly the square of the unmarked population counts the ordered misses. -/
theorem all_misses (U : Finset I) : ∑ x, ∑ y, miss U x y = (U.card:ℝ)^2 := by
  have hr (x) : ∑ y, miss U x y = if x ∈ U then (U.card:ℝ) else 0 := by
    by_cases h : x ∈ U <;> simp [miss,h]
  simp only [hr,indi,sq]

/-- Removing the diagonal removes exactly one miss per unmarked label. -/
theorem distinct_misses (U : Finset I) :
    ∑ x, ∑ y, (if x=y then 0 else miss U x y) = (U.card:ℝ)*(U.card-1:ℝ) := by
  have he (x y) : (if x=y then 0 else miss U x y) =
      miss U x y - if x=y then (if x ∈ U then 1 else 0) else 0 := by
    by_cases h : x=y <;> simp [h,miss]
  simp only [he,sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _),all_misses,indi]
  ring

/-- This is the convention yielding the printed square in Section 5. -/
theorem independent_eq (U : Finset I) :
    independent U = classicalTwoPickFailure (1-U.card/(Fintype.card I:ℝ)) := by
  rw [independent,all_misses,classicalTwoPickFailure,sub_sub_cancel,div_pow]

/-- The ordered distinct-pair count divided by the full number of distinct pairs. -/
theorem fresh_eq (U : Finset I) :
    fresh U = ((U.card:ℝ)*(U.card-1:ℝ))/((Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1)) := by
  rw [fresh,distinct_misses]

/-- The two choices differ strictly whenever both kinds of labels occur. -/
theorem strictly_better {U : Finset I} (h₀ : 0 < U.card) (h₁ : U.card < Fintype.card I) :
    fresh U < independent U := by
  have hx : (0:ℝ) < U.card := by exact_mod_cast h₀
  have hy : (U.card:ℝ) < Fintype.card I := by exact_mod_cast h₁
  have ht : (1:ℝ) < Fintype.card I := by exact_mod_cast (show 1 < Fintype.card I by omega)
  rw [fresh_eq,independent,all_misses,div_lt_div_iff₀
    (mul_pos (hx.trans hy) (sub_pos.mpr ht)) (by positivity)]
  linarith only [mul_pos (mul_pos hx (hx.trans hy)) (sub_pos.mpr hy)]

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
