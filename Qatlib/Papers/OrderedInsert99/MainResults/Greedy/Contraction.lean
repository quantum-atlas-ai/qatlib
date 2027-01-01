/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform contraction of the greedy failure probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}



variable [NeZero n]

private theorem increment {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    b^2 - a^2 ≤ 2*(b-a) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2-b-a by linarith)]

/-- A quantitative gain in total nonnegative amplitude, with no
regularity or nonvanishing assumption on the cotangent sums. -/
theorem gain (n t : ℕ) [NeZero n] :
    1 - prob n t ≤ 2 * (total n (t+1) - total n t) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := total n t / n
  have hs : ∑ p ∈ modes n (t+1), (value n (t+1) p^2-a^2) ≤
      ∑ p ∈ modes n (t+1), 2*(value n (t+1) p-a) := by
    apply sum_le_sum
    intro p hp
    exact increment (lower t p hp) (upper _ _ _)
  rw [sum_sub_distrib, active_energy, sum_const, count, nsmul_eq_mul,
    ← mul_sum, sum_sub_distrib, active_sum, sum_const, count, nsmul_eq_mul] at hs
  have he : (n:ℝ)*a = total n t := mul_div_cancel₀ _ hn.ne'
  have hp : (n:ℝ)*a^2 = prob n t := by
    rw [probability]
    unfold a
    field_simp
  rwa [hp, he] at hs

theorem nondecreasing (n t : ℕ) [NeZero n] : total n t ≤ total n (t+1) := by
  linarith only [gain n t, unit_bound n t]

theorem squared_gain (n t : ℕ) [NeZero n] :
    1 - prob n t ≤ total n (t+1)^2 - total n t^2 := by
  apply (gain n t).trans
  rw [sq_sub_sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [minimum n t, minimum n (t+1)])
    (sub_nonneg.mpr (nondecreasing n t))

theorem monotone (n : ℕ) [NeZero n] : Monotone (prob n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [probability, probability]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (total_nonneg n t) (nondecreasing n t) _) (Nat.cast_nonneg n)

theorem contract (n t : ℕ) [NeZero n] :
    1 - prob n (t+1) ≤ (1 - (n:ℝ)⁻¹) * (1 - prob n t) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h := mul_le_mul_of_nonneg_left (squared_gain n t) (inv_nonneg.mpr hn.le)
  rw [probability, probability]
  rw [probability] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
