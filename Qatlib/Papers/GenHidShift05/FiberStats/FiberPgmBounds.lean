/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Success bounds from matrix-sum fiber counts

[ChildsVanDam2007HiddenShift], [fixed preprint](https://arxiv.org/pdf/quant-ph/0507190v1),
Lemma 1 and Eqs. (15)–(18). The finite expression in Eq. (15) uses the
squared row sums of square roots of the integer counts. The lower bound
uses the fraction of entries at or above the cutoff. A common row total
gives both the counting upper bound and the unit upper bound. The derivation
of Eq. (15) from the quantum measurement is a separate result.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05

variable {X W : Type*} [Fintype X] [Fintype W]

/-- The sum of square roots in a row of matrix-sum fiber counts. -/
noncomputable def fiberRootSum (η : X → W → ℕ) (x : X) : ℝ :=
  ∑ w, Real.sqrt (η x w)

/-- Success probability expression of Eq. (15) for total mass `mass` in each row. -/
noncomputable def fiberPgmSuccess (η : X → W → ℕ) (mass : ℝ) : ℝ :=
  (∑ x, fiberRootSum η x ^ 2) / (mass * Fintype.card X * Fintype.card W)

/-- Number of entries whose fiber is at least as large as the given cutoff. -/
def fiberAboveCount (η : X → W → ℕ) (cutoff : ℕ) : ℕ :=
  ∑ x, ∑ w, if cutoff ≤ η x w then 1 else 0

variable [Nonempty X] [Nonempty W]

/-- A fraction `β` of fibers of size at least `cutoff` gives the lower success bound. -/
theorem fiber_pgm_success_ge (η : X → W → ℕ) (mass β : ℝ) (cutoff : ℕ)
    (hm : 0 < mass) (hβ : 0 ≤ β)
    (habundant : β * (Fintype.card X * Fintype.card W) ≤ fiberAboveCount η cutoff) :
    (cutoff : ℝ) * β ^ 2 * Fintype.card W / mass ≤ fiberPgmSuccess η mass := by
  let nx : ℝ := Fintype.card X
  let nw : ℝ := Fintype.card W
  have hx : 0 < nx := by dsimp [nx]; positivity
  have hw : 0 < nw := by dsimp [nw]; positivity
  have hrow : Real.sqrt cutoff * (fiberAboveCount η cutoff : ℝ) ≤ ∑ x, fiberRootSum η x := by
    unfold fiberAboveCount fiberRootSum
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · rw [mul_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast h)
    · simp
  have hscale : Real.sqrt cutoff * (β * (nx * nw)) ≤ ∑ x, fiberRootSum η x :=
    (mul_le_mul_of_nonneg_left habundant (Real.sqrt_nonneg _)).trans hrow
  have hcs : (∑ x, fiberRootSum η x) ^ 2 ≤ nx * ∑ x, fiberRootSum η x ^ 2 := by
    simpa [nx] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1 : ℝ))
      (fiberRootSum η)
  have hs : (Real.sqrt cutoff * (β * (nx * nw))) ^ 2 ≤ nx * ∑ x, fiberRootSum η x ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hscale 2).trans hcs
  change (cutoff : ℝ) * β ^ 2 * nw / mass ≤ (∑ x, fiberRootSum η x ^ 2) / (mass * nx * nw)
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = (Real.sqrt cutoff * (β * (nx * nw))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [hm.ne']
    _ ≤ _ := hs

/-- Cauchy–Schwarz bounds Eq. (15) by one when each row has total mass `mass`. -/
theorem fiber_pgm_success_le_one (η : X → W → ℕ) (mass : ℝ) (hm : 0 < mass)
    (hrows : ∀ x, (∑ w, (η x w : ℝ)) = mass) :
    fiberPgmSuccess η mass ≤ 1 := by
  have hrow (x : X) : fiberRootSum η x ^ 2 ≤ (Fintype.card W : ℝ) * mass := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : W => (1 : ℝ))
      (fun w => Real.sqrt (η x w))
    rw [← hrows x]
    simpa [fiberRootSum, Real.sq_sqrt (Nat.cast_nonneg _)] using hcs
  apply (div_le_iff₀ (by positivity)).2
  calc
    (∑ x, fiberRootSum η x ^ 2) ≤ ∑ _ : X, (Fintype.card W : ℝ) * mass :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = 1 * (mass * Fintype.card X * Fintype.card W) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
      ring

/-- With integer counts and a common row total, Eq. (15) is at most that total over `|W|`. -/
theorem fiber_pgm_success_le (η : X → W → ℕ) (mass : ℝ) (hm : 0 < mass)
    (hrows : ∀ x, (∑ w, (η x w : ℝ)) = mass) :
    fiberPgmSuccess η mass ≤ mass / Fintype.card W := by
  have hroot (m : ℕ) : Real.sqrt m ≤ (m : ℝ) := by
    cases m with
    | zero => simp
    | succ m =>
      have h : (1 : ℝ) ≤ (Nat.succ m : ℕ) := by exact_mod_cast Nat.succ_pos m
      exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  have hsum : (∑ x, fiberRootSum η x ^ 2) ≤ (Fintype.card X : ℝ) * mass ^ 2 := by
    calc
      _ ≤ ∑ _ : X, mass ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        apply pow_le_pow_left₀ (by unfold fiberRootSum; positivity) _ _
        rw [← hrows x]
        exact Finset.sum_le_sum fun w _ => hroot (η x w)
      _ = _ := by simp [nsmul_eq_mul]
  apply (div_le_iff₀ (by positivity)).2
  apply hsum.trans_eq
  have hn : (Fintype.card W : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-- With fixed integer row totals, Eq. (15) obeys both upper bounds. -/
theorem fiber_pgm_success_le_min (η : X → W → ℕ) (mass : ℝ) (hm : 0 < mass)
    (hrows : ∀ x, (∑ w, (η x w : ℝ)) = mass) :
    fiberPgmSuccess η mass ≤ min 1 (mass / Fintype.card W) :=
  le_min (fiber_pgm_success_le_one η mass hm hrows) (fiber_pgm_success_le η mass hm hrows)

end Qatlib.Papers.GenHidShift05
