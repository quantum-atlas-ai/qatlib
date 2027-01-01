/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Sites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The hypergeometric recurrence and its product upper bound

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {M T : Finset V} {x y : V}


/-- Counting an insertion with the permutation fixed. -/
theorem next_total (M T : Finset V) (π : Equiv.Perm V) :
    (∑ x : V, flag (occupied M (insert x T) π)) =
    (M.card:ℝ) * flag (occupied M T π) := by
  by_cases h : occupied M T π
  · rw [yes h,mul_one]
    have w (x : V) : occupied M (insert x T) π ↔ π.symm x ∈ M := by
      rw [occupied_insert,and_iff_left h]
    simp_rw [w]
    exact (Equiv.sum_comp π.symm (fun x => flag (x ∈ M))).trans (tally_mem M)
  · rw [no h,mul_zero]
    exact Finset.sum_eq_zero fun i _ => no (fun H => h ((occupied_insert _).mp H).2)

/-- The exact recurrence for sampling distinct labels without replacement.
It remains valid when the original event has zero probability. -/
theorem ratio_step (M : Finset V) (hx : x ∉ T) :
    ((Fintype.card V:ℝ)-T.card)*tally (occupied M (insert x T)) =
    ((M.card:ℝ)-T.card)*tally (occupied M T) := by
  let a := tally (occupied M T)
  let b := tally (occupied M (insert x T))
  have row (y : V) : tally (occupied M (insert y T)) = b+flag (y ∈ T)*(a-b) := by
    by_cases h : y ∈ T
    · rw [yes h,Finset.insert_eq_of_mem h]
      unfold a
      ring
    rw [no h,zero_mul,add_zero]
    exact fresh_count M h hx
  have eq : (∑ y, tally (occupied M (insert y T))) = (M.card:ℝ)*a := by
    unfold a tally
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => next_total M T π
  simp_rw [row] at eq
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_mul,show (∑ y, flag (y ∈ T)) = (T.card:ℝ) from tally_mem T] at eq
  change ((Fintype.card V:ℝ)-T.card)*b = ((M.card:ℝ)-T.card)*a
  linarith

/-- No independence hypothesis is required for the multiplicative bound. -/
theorem extra_site (M : Finset V) (hx : x ∉ T) :
    chance (occupied M (insert x T)) ≤
      ((M.card:ℝ)/Fintype.card V)*chance (occupied M T) := by
  have hv : 0 < (Fintype.card V:ℝ) := by
    have : Nonempty V := ⟨x⟩
    positivity
  have hs : tally (occupied M (insert x T)) ≤ tally (occupied M T) :=
    tally_mono fun π h => ((occupied_insert π).mp h).2
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T.card)
  unfold chance
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (le_div_iff₀ hv).mpr
  linarith [ratio_step M hx]

/-- Probability that all specified sites belong to the randomly permuted set. -/
theorem without_replacement (M T : Finset V) :
    chance (occupied M T) ≤ ((M.card:ℝ)/Fintype.card V)^T.card := by
  induction T using Finset.induction_on with
  | empty => simpa using chance_one (occupied M ∅)
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    exact (extra_site M hi).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
