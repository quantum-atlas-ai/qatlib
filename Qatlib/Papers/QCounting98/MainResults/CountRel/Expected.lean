/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Ledger
public import Qatlib.Papers.QCounting98.MainResults.CountRel.Weight

@[expose] public section

/-!
# Two-sided unconditional expected Boolean query cost of CountRel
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

open Qatlib.Foundations.QueryWordCore.Circuit

/-- The sum of query costs weighted by the actual first-stop distribution. -/
def expected (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) : ℝ :=
  ∑' i, stop U F i * ledger V U (fun _ => QueryCount) i

/-- Even disregarding all premature stops, the average precision is at least half
the square-root scale. -/
theorem weight_lower (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    scale N (sourceMarked F).card / 2 ≤ ∑' i, weight U F i := by
  have hs (i : ℕ) : safe U F i * scale N (sourceMarked F).card ≤ weight U F i := by
    unfold safe
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (scale_le_grid hp ht h) (stop_bounds U F i).1
    rw [zero_mul]
    exact weight_nonneg _ _ _
  have h := hasSum_le hs ((safe_summable U F hp ht).hasSum.mul_right _)
    (weight_upper U F hp ht).1.hasSum
  have hx := scale_positive hp ht
  linarith only [h, hx, mul_le_mul_of_nonneg_right (safe_total U F hp ht) hx.le]

/-- Cost inequalities per term are valid regardless of how early or late the exit was. -/
theorem weighted_bill (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (i : ℕ) :
    ((2 * pairs N + 1 + c : ℕ) : ℝ) * weight U F i ≤
      stop U F i * ledger V U (fun _ => QueryCount) i ∧
    stop U F i * ledger V U (fun _ => QueryCount) i ≤
      ((2 * (2 * pairs N + 1) + c : ℕ) : ℝ) * weight U F i := by
  rw [paid, weight]
  obtain ⟨hl, hu⟩ := bill_bounds N c i
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) (stop_bounds U F i).1
  have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu) (stop_bounds U F i).1
  rw [Nat.cast_mul, mul_left_comm] at h₁
  rw [Nat.cast_mul, mul_left_comm] at h₂
  exact ⟨h₁, h₂⟩

/-- Convergence of the full expected query bill follows from the late tail bound. -/
theorem expected_sum (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    HasSum (fun i => stop U F i * ledger V U (fun _ => QueryCount) i) (expected V U F) :=
  (Summable.of_nonneg_of_le
    (fun i => mul_nonneg (stop_bounds U F i).1 (Nat.cast_nonneg _))
    (fun i => (weighted_bill V U F i).2) ((weight_upper U F hp ht).1.mul_left _)).hasSum

/-- Two-sided bounds with the exact repetition budget visible. The upper bound
charges all failed pilot calls, including the infinite late tail. -/
theorem expected_bounds (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    ((2 * pairs N + 1 + c : ℕ) : ℝ) * (scale N (sourceMarked F).card / 2) ≤ expected V U F ∧
    expected V U F ≤ ((2 * (2 * pairs N + 1) + c : ℕ) : ℝ) *
      (48 * scale N (sourceMarked F).card) := by
  have he := expected_sum V U F hp ht
  have hw := weight_upper U F hp ht
  exact ⟨(mul_le_mul_of_nonneg_left (weight_lower U F hp ht) (Nat.cast_nonneg _)).trans
    (hasSum_le (fun i => (weighted_bill V U F i).1) (hw.1.hasSum.mul_left _) he),
    (hasSum_le (fun i => (weighted_bill V U F i).2) he (hw.1.hasSum.mul_left _)).trans
      (mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg _))⟩

end Qatlib.Papers.QCounting98.MainResults.CountRel
