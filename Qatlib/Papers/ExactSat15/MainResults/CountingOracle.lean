/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSat15.MainResults.SearchComplexity
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.ExactCountingCost

@[expose] public section

/-!
# Counting legal XOR candidates

The counting application in [arXiv:1512.00859v1](https://arxiv.org/abs/1512.00859v1), p. 6, searches the
affine XOR solution space and marks its candidates that pass the remaining
legality check. The theorem bounds expected Boolean oracle calls.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ExactSat15.MainResults

open Qatlib.Papers.ExactSat15.MainResults.SearchComplexity
open Qatlib.Papers.ExactSat15.MainResults.XorReductionSubspace
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

/-- Count Boolean-marked candidates after enumerating the affine solution space
of a consistent system of XOR constraints. The cost uses the number of
legal candidates, with at least one and at most half of the search space marked.
It counts oracle calls and does not include the gate cost of testing legality. -/
theorem xor_candidate_counting_queries_le {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (hne : Nonempty (xorSolutionSet A b)) (legal : xorSolutionSet A b → Bool)
    (hpos : 1 ≤ (sourceMarked legal).card)
    (hhalf : 2 * (sourceMarked legal).card ≤ Fintype.card (xorSolutionSet A b)) :
    actualExactExpectedQueries (Fintype.card_pos_iff.mpr hne)
        (legal ∘ (Fintype.equivFin (xorSolutionSet A b)).symm) ≤
      (160 * Real.pi + 291) * countingQueryCost n (Matrix.rank A) (sourceMarked legal).card := by
  let e := Fintype.equivFin (xorSolutionSet A b)
  have hc : (sourceMarked (legal ∘ e.symm)).card = (sourceMarked legal).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun i => ⟨e.symm i, by simpa [sourceMarked] using i.property⟩
        invFun := fun x => ⟨e x, by simpa [sourceMarked] using x.property⟩
        left_inv := fun i => Subtype.ext (e.apply_symm_apply i)
        right_inv := fun x => Subtype.ext (e.symm_apply_apply x) }
  have hh : ((sourceMarked (legal ∘ e.symm)).card : ℝ) ≤
      (Fintype.card (xorSolutionSet A b) : ℝ) / 2 := by
    rw [hc]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact_mod_cast hhalf
  calc
    _ ≤ (160 * Real.pi + 291) *
        Real.sqrt (((sourceMarked (legal ∘ e.symm)).card : ℝ) *
          Fintype.card (xorSolutionSet A b)) :=
      actual_exact_expected_queries_le (Fintype.card_pos_iff.mpr hne)
        (legal ∘ e.symm) (by rw [hc]; exact_mod_cast hpos) hh
    _ = _ := by
      rw [hc, counting_solution_count A b hne, countingQueryCost, Nat.cast_pow]
      norm_num

end Qatlib.Papers.ExactSat15.MainResults
