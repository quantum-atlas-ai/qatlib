/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.GridWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the comparison over all transpositions

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- Count favorable words over the complete grid instead of estimating
separately the probability of a crossing at any given site. -/
theorem word_count (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1) (π : Equiv.Perm (Bits n)) :
    tally (fun x => g < minGap (toggle x π)) * (g^2/16) ≤
      (n:ℝ)*cuts n g*n^2 := by
  unfold tally
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun x _ => charged hn hg h1 π x).trans_eq ?_
  rw [Finset.sum_comm]
  have e (m : ℕ) :
      (∑ x, ∑ j ∈ Finset.Icc 1 (cuts n g), weightAt π g m j x) =
      (cuts n g:ℝ)*(n:ℝ)^2 := by
    rw [Finset.sum_comm]
    simp [weight_total_at,Nat.card_Icc]
  simp [e,Nat.card_Icc,mul_assoc]

/-- Each fixed input transposition preserves the number of permutations
in any event. Hence the sum of the individual counts recovers the full law. -/
theorem swap_count (P : Equiv.Perm (Bits n) → Prop) :
    (∑ π, tally (fun x => P (toggle x π))) = (2:ℝ)^n * tally P := by
  unfold tally
  rw [Finset.sum_comm]
  have h (x : Bits n) :
      (∑ π, flag (P (toggle x π))) = ∑ π, flag (P π) :=
    Equiv.sum_comp (toggle x) (fun π => flag (P π))
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size_bits,Nat.cast_pow,Nat.cast_ofNat]

/-- Total number of outcomes satisfying the large-gap event, times
the cost of each, cannot exceed the comparison budgets. -/
theorem grid_cost (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1) :
    (2:ℝ)^n * chance (fun π : Equiv.Perm (Bits n) => g < minGap π) * (g^2/16)
      ≤ n*cuts n g*(n:ℝ)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun π _ => word_count hn hg h1 π)
  rw [← Finset.sum_mul,swap_count (fun π => g < minGap π),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h
  unfold chance
  rw [← mul_div_assoc ((2:ℝ)^n),div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rwa [mul_comm _ (Fintype.card (Equiv.Perm (Bits n)):ℝ)]

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
