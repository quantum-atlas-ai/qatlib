/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.Asymptotic

/-!
# Symmetry and monotonicity for cyclic ordered search

[ChildsLee2008], §§3–4, uses rotations of the cyclic input family. At length four,
reflection is also a coordinate automorphism and fails to commute with rotation.
In §6 the comparison matrix uses the central-binomial sequence and its reversal.
Their adjacent ratios satisfy the strict inequality in Lemma 6.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.AdversarySrch07.MainResults

open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence

/-- At circle length four, rotation and reflection preserve every input up to a bijective
relabeling, yet their coordinate actions do not commute. This rules out a cyclic full
automorphism group under the coordinate-permutation definition in §3. -/
theorem osp_four_noncommuting_symmetries :
    (∀ x j : Fin 4, ospInput 2 x (j + 1) = ospInput 2 (x + 1) j) ∧
    (∀ x j : Fin 4, ospInput 2 x j.rev = ospInput 2 (2 - x) j) ∧
    (∀ x : Fin 4, 2 - (2 - x) = x) ∧
    (∃ j : Fin 4, (j + 1).rev ≠ j.rev + 1) := by
  decide

/-- The two halves of every source oracle give complementary answers. A query to the
second half can use the corresponding first-half address and flip its answer bit. -/
theorem ospInput_second_half (n : ℕ) (x : Fin (2 * n)) (j : Fin n) :
    ospInput n x ⟨j.val + n, by omega⟩ =
      1 - ospInput n x ⟨j.val, by omega⟩ := by
  let t := (x.val + j.val) % (2 * n)
  have ht : t < 2 * n := Nat.mod_lt _ (by have := j.isLt; omega)
  have he : (x.val + (j.val + n)) % (2 * n) = (t + n) % (2 * n) := by
    simp [t, Nat.add_assoc]
  simp only [ospInput, he]
  change (if (t + n) % (2 * n) < n then (1 : Fin 2) else 0) =
    1 - (if t < n then 1 else 0)
  by_cases h : t < n
  · rw [Nat.mod_eq_of_lt (show t + n < 2 * n by omega), ite_eq_right (by omega), ite_eq_left h]
    decide
  · have ha : t + n = t - n + 2 * n := by omega
    rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (show t - n < 2 * n by omega),
      ite_eq_left (by omega), ite_eq_right h]
    decide

/-- Consecutive central-binomial weights decrease strictly, including at index zero. -/
theorem xi_succ_lt (i : ℕ) : xi (i + 1) < xi i := by
  rw [xi_succ_ratio, div_lt_iff₀ (by positivity)]
  nlinarith [xi_pos i]

/-- On adjacent indices of the length-`n` vector and its reversal, their ratios
satisfy the hypothesis of [ChildsLee2008], Lemma 6. -/
theorem xi_reverse_ratio_lt {n i : ℕ} (hi : i + 1 < n) :
    xi (n - 1 - i) / xi (n - 1 - (i + 1)) < xi i / xi (i + 1) := by
  have hrev : n - 1 - i = n - 1 - (i + 1) + 1 := by omega
  apply lt_trans (b := (1 : ℝ))
  · rw [div_lt_one (xi_pos _), hrev]
    exact xi_succ_lt _
  · rw [one_lt_div (xi_pos _)]
    exact xi_succ_lt _

/-- The coefficient of degree `m` in the cumulative squared-weight series includes
the endpoint `m`. Its excess over the even SDP objective in Corollary 5 is positive
and at most `2/(m+1)`. -/
theorem cumulative_even_objective_error (m : ℕ) :
    let gap := 2 * (∑ i ∈ Finset.range (m + 1), xi i ^ 2) -
      OptimalBound.objective (2 * m) (OptimalBound.gammaEven m)
    gap = 2 * xi m ^ 2 ∧ 0 < gap ∧ gap ≤ 2 / ((m : ℝ) + 1) := by
  dsimp only
  rw [OptimalBound.objective_gammaEven m, AM, Nat.sub_zero, Finset.sum_range_succ]
  simp only [Nat.add_zero, ← sq]
  have h := Asymptotic.xi_sq_le_inv_succ m
  have hp := Asymptotic.xi_sq_pos m
  constructor
  · ring
  constructor
  · linarith
  · rw [div_eq_mul_inv] at h ⊢
    linarith

end Qatlib.Papers.AdversarySrch07.MainResults
