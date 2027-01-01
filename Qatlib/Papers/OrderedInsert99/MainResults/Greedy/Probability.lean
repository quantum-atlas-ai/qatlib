/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Sum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success probabilities of the phase-aligned algorithm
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


/-- Actual invariant success probability at the chosen stopping time. -/
def prob (n t : ℕ) : ℝ := successProbability n t (schedule n)

variable [NeZero n]

theorem amplitude (n t : ℕ) [NeZero n] :
    successAmplitude n t (schedule n) = (((sqrt n)⁻¹ * total n t : ℝ):ℂ) := by
  rw [successAmplitude, evolves, total, mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : p.val%2 = t%2
  · simp [targetAmp, h, wave]
  · rw [active _ _ p h, inactive _ _ h]
    simp

theorem probability (n t : ℕ) [NeZero n] : prob n t = total n t ^ 2 / n := by
  rw [prob, successProbability, amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem unit_bound (n t : ℕ) [NeZero n] : prob n t ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h := sq_sum_le_card_mul_sum_sq (s := modes n t) (f := value n t)
  rw [active_sum, active_energy, count, mul_one] at h
  rw [probability, div_le_iff₀ hn, one_mul]
  exact h

theorem first_total (n : ℕ) [NeZero n] : total n 1 = sinSum n := by
  rw [total, ← sum_qnorm_zero _ (NeZero.pos n)]
  apply sum_congr rfl
  intro i _
  rw [step, queryStep, ← evolves, psi, sum_eq_single (zidx n (NeZero.pos n))]
  · simp [startState, zidx]
  · intro j _ hj
    have h : j.val ≠ 0 := fun he => hj (Fin.ext he)
    simp [startState, h]
  · simp

theorem first (n : ℕ) [NeZero n] : prob n 1 = (sinSum n)^2 / n := by
  rw [probability, first_total]

theorem best_one (n : ℕ) [NeZero n] (α : ℕ → Idx n → ℝ) :
    successProbability n 1 α ≤ prob n 1 := by
  have h := invariant_success_bound n 1 (NeZero.pos n) α
  rw [first]
  simpa [div_eq_mul_inv, mul_comm] using h

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
