/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Crowding
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Entries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The low-cost set includes the word of weight zero

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Full preimage of the Hamming threshold, including the zero word. -/
def cheap (n : ℕ) (q : ℝ) :=
  Finset.univ.filter (fun x : Bits n => (weight x:ℝ) ≤ n*q)

/-- Membership after permutation is exactly a cost test. -/
theorem cheap_cost (π : Equiv.Perm (Bits n)) (x : Bits n) (q : ℝ) :
    π.symm x ∈ cheap n q ↔ cost π x ≤ n*q := by simp [cheap,cost]

/-- The missing term at the foot of page 9 has coefficient one. -/
theorem origin_cheap {q : ℝ} (hc : 0 ≤ q) : origin n ∈ cheap n q := by
  simp only [cheap,Finset.mem_filter,Finset.mem_univ,weight_origin,Nat.cast_zero,true_and]
  exact mul_nonneg (Nat.cast_nonneg _) hc

/-- Excluding the zero level removes exactly one site. -/
theorem missing_term (n : ℕ) {q : ℝ} (hc : 0 ≤ q) :
    ((cheap n q).filter fun x => 0 < weight x).card + 1 = (cheap n q).card := by
  have he : ((cheap n q).filter fun x => 0 < weight x) = (cheap n q).erase (origin n) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_erase,Nat.pos_iff_ne_zero,
      ne_eq,zero_weight,and_comm]
  rw [he]
  exact Finset.card_erase_add_one (origin_cheap hc)

/-- A generating function bound for any Hamming threshold. -/
theorem cheap_moment (n : ℕ) (q : ℝ) {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) :
    ((cheap n q).card:ℝ) * u ^ ((n:ℝ)*q) ≤ (1+u)^n := by
  rw [← weight_poly]
  calc
    _ = ∑ _x ∈ cheap n q, u ^ ((n:ℝ)*q) := by simp
    _ ≤ ∑ x ∈ cheap n q, u ^ weight x := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu hv (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      positivity

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
