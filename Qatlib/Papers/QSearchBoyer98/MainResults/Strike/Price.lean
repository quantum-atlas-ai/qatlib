/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# An amortized lookup budget for all remaining verified solutions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


/-- The last completely empty search is charged in full. -/
def price (N : ℕ) (q : ℝ) (r : ℕ) : ℝ :=
  4*budget N q + 152*sqrt N*sqrt r

theorem price_nonneg (N : ℕ) (q : ℝ) (r : ℕ) : 0 ≤ price N q r := by
  unfold price
  positivity

/-- Each residual scale pays for at most four capped searches. -/
theorem price_step (N : ℕ) (q : ℝ) (r : ℕ) :
    price N q r + 4 * (19 * (sqrt N / sqrt (r+1:ℝ))) ≤ price N q (r+1) := by
  have hp : 0 < sqrt (r+1:ℝ) := by positivity
  have hx : (sqrt r) ^ 2 = r := Real.sq_sqrt (by positivity)
  have hy : (sqrt (r+1:ℝ)) ^ 2 = r+1 := Real.sq_sqrt (by positivity)
  have hu : 1 / sqrt (r+1:ℝ) ≤ 2*(sqrt (r+1:ℝ) - sqrt r) := by
    rw [div_le_iff₀ hp]
    nlinarith only [hx,hy,sq_nonneg (sqrt (r+1:ℝ) - sqrt r)]
  rw [price,price,Nat.cast_add,Nat.cast_one,div_eq_mul_one_div (sqrt N)]
  linarith only [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg N)]

/-- For any fixed confidence, this is the claimed O(√(tN)) cost when
at least one solution exists. There is an additional √N cost at t=0. -/
theorem price_le (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) (r : ℕ) :
    price N q r ≤ (80*q+152) * sqrt N * max 1 (sqrt r) := by
  have hp : 0 ≤ q := by linarith
  have hl : 1 ≤ max 1 (sqrt r) := le_max_left _ _
  have hu : sqrt r ≤ max 1 (sqrt r) := le_max_right _ _
  rw [price]
  linarith only [budget_le hN hq,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ q*sqrt N),
    mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg N)]

/-- The cost allowance telescopes simultaneously with the error allowance. -/
theorem payments (hN : 0 < N) (A : Finset (Fin N)) {q : ℝ} (hq : 0 < q)
    (r : ℕ) (hr : A.card = r+1) :
    miss A (budget N q)^4 + loss q r ≤ loss q A.card ∧
      price N q r + 4 * charge A (budget N q) ≤ price N q A.card := by
  have ha : 0 < A.card := by omega
  have he := miss_four hN A ha hq
  have hb := charge_le A (budget N q) hN ha
  rw [hr,Nat.cast_add,Nat.cast_one] at he hb
  rw [hr]
  exact ⟨(add_le_add_left he _).trans (loss_step hq r),
    (add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) _).trans
      (price_step N q r)⟩

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
