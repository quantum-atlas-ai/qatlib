/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Safe

@[expose] public section

/-!
# Summability of the stopping grid with all late histories charged
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- Contribution of exits at one stage to the expected precision. -/
def weight (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : ℝ :=
  stop U F i * grid i

/-- Every weighted term is nonnegative. -/
theorem weight_nonneg (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    0 ≤ weight U F i :=
  mul_nonneg (stop_bounds U F i).1 (Nat.cast_nonneg _)

/-- At the high-frequency transition, the clock doubles while the reach probability
falls by at least a factor four. The weighted tail therefore decays geometrically. -/
theorem weight_tail (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) {j : ℕ}
    (hh : ∀ i, j ≤ i → 2 ≤ (grid i : ℝ) * phase N (sourceMarked F).card)
    (d : ℕ) : weight U F (d+j) ≤ (1/2 : ℝ)^d * grid j := by
  rw [Nat.add_comm d j, weight]
  have h := (stop_bounds U F (j+d)).2.1.trans (late_tail U F ht hh d)
  refine le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_
  rw [grid_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    show (1/4 : ℝ) * 2 = 1/2 by norm_num]

/-- The weighted tail series is bounded by twice the transition precision. -/
theorem weight_tail_sum (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) {j : ℕ}
    (hh : ∀ i, j ≤ i → 2 ≤ (grid i : ℝ) * phase N (sourceMarked F).card) :
    Summable (weight U F) ∧ (∑' d, weight U F (d+j)) ≤ 2 * grid j := by
  have hg : HasSum (fun d : ℕ => (1/2 : ℝ)^d * grid j) (2 * grid j) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_right (grid j : ℝ)
    rw [show ((1 : ℝ) - 1/2)⁻¹ = 2 by norm_num] at h
    exact h
  have ht' := Summable.of_nonneg_of_le (fun d => weight_nonneg U F (d+j))
    (weight_tail U F ht hh) hg.summable
  exact ⟨(summable_nat_add_iff j).mp ht', hasSum_le (weight_tail U F ht hh) ht'.hasSum hg⟩

/-- Both the prefix and the entire tail contribute to this first-moment bound. -/
theorem weight_upper (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    Summable (weight U F) ∧
      (∑' i, weight U F i) ≤ 48 * scale N (sourceMarked F).card := by
  obtain ⟨j, _, hj, hh⟩ := transition hp ht
  obtain ⟨hs, hd⟩ := weight_tail_sum U F ht hh
  have hl : ∑ i ∈ range j, weight U F i ≤ (grid j : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range j, stop U F i * (grid j : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (grid_mono.monotone (mem_range.mp hi).le)) (stop_bounds U F i).1
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _)
          (by linarith only [partial_mass U F j, (reach_bounds U F j).1])
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add j]
  linarith only [hj, hl, hd]

end Qatlib.Papers.QCounting98.MainResults.CountRel
