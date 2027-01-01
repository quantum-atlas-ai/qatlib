/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Exposed
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite probability for a prescribed set

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {M T : Finset V} {x y : V}


/-- Iteration of the one-site recurrence before any divisions. -/
theorem falling_count (h : T.card ≤ M.card) :
    ((Fintype.card V).descFactorial T.card:ℝ) * tally (occupied M T) =
    (M.card.descFactorial T.card:ℝ) * Fintype.card (Equiv.Perm V) := by
  induction T using Finset.induction_on with
  | empty => simp [tally,flag,occupied]
  | @insert x T hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h ⊢
    have htm : T.card ≤ M.card := by omega
    have htv := Finset.card_le_univ T
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub htm,Nat.cast_sub htv]
    rw [mul_right_comm,ratio_step M hx]
    linear_combination ((M.card:ℝ)-T.card) * ih htm

/-- Asking for more positions than the size of the set is impossible. -/
theorem no_room (h : M.card < T.card) : tally (occupied M T) = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  apply no
  intro he
  have e := Finset.card_le_card ((occupied_image π).mp he)
  rw [Finset.card_map] at e
  exact (Nat.not_le_of_lt h) e

/-- The chance is a ratio of binomial coefficients, also when the numerator is zero. -/
theorem exact_chance (M T : Finset V) :
    chance (occupied M T) =
      (M.card.choose T.card:ℝ)/(Fintype.card V).choose T.card := by
  have hd : 0 < (((Fintype.card V).choose T.card):ℝ) := by
    exact_mod_cast Nat.choose_pos (Finset.card_le_univ T)
  have he : 0 < (Fintype.card (Equiv.Perm V):ℝ) := by positivity
  unfold chance
  apply (div_eq_div_iff he.ne' hd.ne').mpr
  by_cases h : T.card ≤ M.card
  · have e := falling_count h
    simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at e
    apply mul_left_cancel₀ (show (T.card.factorial:ℝ) ≠ 0 by positivity)
    linarith
  · have hh : M.card < T.card := by omega
    rw [no_room hh,Nat.choose_eq_zero_of_lt hh]
    simp

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
