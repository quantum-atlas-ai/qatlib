/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Strings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting cost levels and the mean energy

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ}

/-- Multiplicities of the diagonal levels are preserved exactly by relabelling. -/
theorem level_count (π : Equiv.Perm (Bits n)) (j : ℕ) :
    (Finset.univ.filter (fun x : Bits n => weight (π.symm x) = j)).card =
    (Finset.univ.filter (fun x : Bits n => weight x = j)).card := by
  apply Finset.card_bij' (fun x _ => π.symm x) (fun y _ => π y)
  · simp
  · simp
  · simp
  · simp

/-- The unique one-string of a specified site has weight one. -/
theorem turn_origin (i : Fin n) : weight (turn i (origin n)) = 1 := by
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp [turn,origin]
  · intro j _ h
    simp [turn,origin,h]
  · simp

/-- A specified bit is unbiased over all words. -/
theorem bit_total (i : Fin n) :
    2 * (∑ x : Bits n, ((x i).toNat:ℝ)) = (Fintype.card (Bits n):ℝ) := by
  have h := Equiv.sum_comp (turnPerm i) (fun x : Bits n => ((x i).toNat:ℝ))
  rw [two_mul]
  calc
    _ = ∑ x : Bits n, (((turnPerm i x) i).toNat:ℝ) + ∑ x : Bits n, ((x i).toNat:ℝ) := by
          rw [h]
    _ = ∑ _x : Bits n, (1:ℝ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          change ((turn i x i).toNat:ℝ) + _ = _
          cases hx : x i <;> simp [turn,hx]
    _ = _ := by simp

/-- The unnormalized expectation of the scrambled diagonal in the flat vector. -/
theorem weight_total (π : Equiv.Perm (Bits n)) :
    (∑ x : Bits n, (weight (π.symm x):ℝ)) = (n:ℝ)/2*Fintype.card (Bits n) := by
  rw [Equiv.sum_comp π.symm (fun y => (weight y:ℝ))]
  simp only [weight,Nat.cast_sum]
  rw [Finset.sum_comm]
  have b (i : Fin n) :
      (∑ x : Bits n, ((x i).toNat:ℝ)) = (Fintype.card (Bits n):ℝ)/2 := by
    linarith [bit_total i]
  simp_rw [b]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The Hamming level generating function, including the word of weight zero. -/
theorem weight_poly (n : ℕ) (u : ℝ) :
    (∑ x : Bits n, u ^ weight x) = (1+u)^n := by
  have h := Fintype.prod_sum (fun (_i : Fin n) (b : Bool) => u^b.toNat)
  simpa [Bits,Fintype.sum_bool,add_comm,Finset.prod_pow_eq_pow_sum,weight] using h.symm

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
