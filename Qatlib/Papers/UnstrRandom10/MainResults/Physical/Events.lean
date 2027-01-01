/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite union and complement bounds for the uniform draw

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {Ω I : Type} [Fintype Ω] {p q : Ω → Prop}

/-- Inclusion between finite events. -/
theorem tally_mono (h : ∀ i, p i → q i) : tally p ≤ tally q :=
  Finset.sum_le_sum fun i _ => flag_le (h i)

/-- Number of outcomes is nonnegative. -/
theorem tally_nn (p : Ω → Prop) : 0 ≤ tally p :=
  Finset.sum_nonneg fun _ _ => flag_nn _

/-- The probability of a finite event is nonnegative. -/
theorem chance_nn (p : Ω → Prop) : 0 ≤ chance p :=
  div_nonneg (tally_nn _) (Nat.cast_nonneg _)

/-- The probability of an event is at most that of a containing event. -/
theorem chance_mono (h : ∀ i, p i → q i) : chance p ≤ chance q :=
  div_le_div_of_nonneg_right (tally_mono h) (Nat.cast_nonneg _)

/-- Uniform measure of the complement. -/
theorem chance_not [Nonempty Ω] (p : Ω → Prop) :
    chance (fun i => ¬p i) = 1-chance p := by
  have hh (i : Ω) : flag (¬p i)+flag (p i) = 1 := by
    by_cases h : p i <;> simp [flag,h]
  unfold chance tally
  apply eq_sub_of_add_eq
  rw [← add_div,← Finset.sum_add_distrib]
  simp_rw [hh]
  simp [div_self, Fintype.card_ne_zero]

/-- Normalization gives the probability upper bound. -/
theorem chance_one [Nonempty Ω] (p : Ω → Prop) : chance p ≤ 1 := by
  have e := chance_nn (fun i => ¬p i)
  rw [chance_not] at e
  exact sub_nonneg.mp e

/-- The probability of failure is at most the cost of a finite witness family. -/
theorem chance_union (T : Finset I) (P : Ω → I → Prop)
    (h : ∀ w, p w → ∃ i ∈ T, P w i) :
    chance p ≤ ∑ i ∈ T, chance (fun w => P w i) := by
  have e (w : Ω) : flag (p w) ≤ ∑ i ∈ T, flag (P w i) := by
    by_cases hp : p w
    · obtain ⟨i,hi,hp'⟩ := h w hp
      have h1 := Finset.single_le_sum (f := fun j => flag (P w j)) (fun j _ => flag_nn _) hi
      simpa only [yes hp,yes hp'] using h1
    rw [no hp]
    exact Finset.sum_nonneg fun i _ => flag_nn _
  unfold chance tally
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (Finset.sum_le_sum (s := Finset.univ) (fun w _ => e w)).trans_eq Finset.sum_comm

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
