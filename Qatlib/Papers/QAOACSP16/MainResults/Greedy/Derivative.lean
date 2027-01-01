/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two evaluations of a clause along one variable

The sign convention sends true to +1. The derivative is half
the difference and the offset is the midpoint less the uniform
mean. Both ignore the current value at the replaced coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open TypicalQaoa.QaoaState
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The discrete derivative Q in Section 6. -/
def slope (Q : Predicate V) (j : V) (x : V → Bool) :=
  (Q.val (Function.update x j true) - Q.val (Function.update x j false))/2

/-- The centered remainder R in the one-site decomposition. -/
def offset (Q : Predicate V) (j : V) (x : V → Bool) :=
  (Q.val (Function.update x j true) + Q.val (Function.update x j false))/2 - constraintMean Q

/-- The site can affect the predicate for at least one setting of
the other variables. -/
def essential (Q : Predicate V) (j : V) := ∃ x, slope Q j x ≠ 0

variable (Q : Predicate V) (j : V)

/-- Full-scope nonvanishing implies that the site has an effect. -/
theorem of_top (hj : j ∈ Q.scope) (h : Walsh.coeff Q.val Q.scope ≠ 0) :
    essential Q j := by
  by_contra hn
  apply h
  refine Walsh.ignored hj ?_
  intro x
  have hz : slope Q j x = 0 := by
    by_contra hc
    exact hn ⟨x,hc⟩
  unfold slope at hz
  have he : Q.val (Function.update x j true) = Q.val (Function.update x j false) := by
    linarith
  unfold flipAt
  cases hh : x j
  · rw [Bool.not_false,he,← hh,Function.update_eq_self]
  · rw [Bool.not_true,← he,← hh,Function.update_eq_self]

/-- The measured derivative is bounded even for tables taking
arbitrary values in [0,1]. -/
theorem slope_bound (h : ∀ x, Q.val x ∈ Set.Icc (0:ℝ) 1) (x : V → Bool) :
    |slope Q j x| ≤ 1 := by
  obtain ⟨a,b⟩ := h (Function.update x j true)
  obtain ⟨c,d⟩ := h (Function.update x j false)
  rw [slope,abs_le]
  constructor <;> linarith

/-- Assignments agreeing on the scope outside j have equal
slices, for both input values at j. -/
theorem slice_eq {x y : V → Bool} (h : ∀ i ∈ Q.scope, i ≠ j → x i = y i) (b : Bool) :
    Q.val (Function.update x j b) = Q.val (Function.update y j b) := by
  apply Q.locality
  intro i hi
  by_cases hij : i = j
  · simp [hij]
  · simp [hij,h i hi hij]

/-- Exact centered gain from choosing an arbitrary value at j,
with all other variables in the scope fixed. -/
theorem split {x y : V → Bool} (h : ∀ i ∈ Q.scope, i ≠ j → x i = y i) :
    Q.val y - constraintMean Q = offset Q j x + sgn (y j) * slope Q j x := by
  have he := slice_eq Q j h (y j)
  rw [Function.update_eq_self] at he
  rw [← he,slope,offset]
  cases y j <;> norm_num [sgn] <;> ring

variable {P : Type} [Fintype P] (L : FinDist P) (q : P → Predicate V)
variable (ht : IsTypical q L)
include ht

/-- The derivative has zero mean over the clause draw for every
fixed setting of the remaining variables. -/
theorem slope_centered (x : V → Bool) :
    L.expect (fun p => slope (q p) j x) = 0 := by
  have h (z : V → Bool) := ht z
  unfold FinDist.expect at h ⊢
  simp only [slope,mul_sub,← mul_div_assoc,← Finset.sum_div,Finset.sum_sub_distrib] at *
  linarith only [h (Function.update x j true),h (Function.update x j false)]

/-- Centering the midpoint removes its expected contribution. -/
theorem offset_centered (x : V → Bool) :
    L.expect (fun p => offset (q p) j x) = 0 := by
  have h (z : V → Bool) := ht z
  unfold FinDist.expect at h ⊢
  simp only [offset,mul_sub,mul_add,← mul_div_assoc,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_add_distrib] at *
  linarith only [h (Function.update x j true),h (Function.update x j false)]

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
