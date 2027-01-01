/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Process
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Active parity sums and the real part of a greedy query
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


/-- The active indices after t queries. -/
def modes (n t : ℕ) := univ.filter (fun p : Idx n => p.val%2 = t%2)

/-- Sum of the nonnegative amplitudes. -/
def total (n t : ℕ) := ∑ p, value n t p

theorem on_mode (n t : ℕ) (p : Idx n) : p ∈ modes n t ↔ p.val%2 = t%2 := by
  simp [modes]

theorem total_nonneg (n t : ℕ) : 0 ≤ total n t := sum_nonneg (fun _ _ => nonneg _ _ _)

variable [NeZero n]

theorem count (n t : ℕ) [NeZero n] : (modes n t).card = n :=
  card_filter_parity n _ (NeZero.pos n) (by omega)

theorem active_sum (n t : ℕ) [NeZero n] : ∑ p ∈ modes n t, value n t p = total n t := by
  apply sum_subset (subset_univ _)
  intro p _ hp
  exact inactive t p (mt (on_mode n t p).mpr hp)

theorem active_energy (n t : ℕ) [NeZero n] :
    ∑ p ∈ modes n t, value n t p ^ 2 = 1 := by
  rw [← energy n t]
  apply sum_subset (subset_univ _)
  intro p _ hp
  rw [inactive t p (mt (on_mode n t p).mpr hp)]
  norm_num

theorem initial (n : ℕ) [NeZero n] : total n 0 = 1 := by
  rw [total, sum_eq_single (0 : Idx n)]
  · simp [value]
  · intro p _ hp
    exact ite_eq_right (fun he => hp (Fin.ext he))
  · simp

theorem minimum (n t : ℕ) [NeZero n] : 1 ≤ total n t := by
  rw [← energy n t, total]
  apply sum_le_sum
  intro p _
  exact pow_le_of_le_one (nonneg n t p) (upper n t p) (by decide)

theorem query_re (t : ℕ) (p : Idx n) (hp : p ∈ modes n (t+1)) :
    (queryStep n (wave n t) p).re = total n t / n := by
  have hpar := (on_mode _ _ _).mp hp
  rw [queryStep, Complex.re_sum, total, sum_div]
  apply sum_congr rfl
  intro q _
  by_cases h : q.val%2 = t%2
  · rw [wave, Complex.mul_re, real_part p q (by omega)]
    simp [div_eq_mul_inv, mul_comm]
  · rw [active n t q h, inactive t q h]
    simp

theorem lower (t : ℕ) (p : Idx n) (hp : p ∈ modes n (t+1)) :
    total n t / n ≤ value n (t+1) p := by
  rw [step, ← query_re t p hp]
  exact Complex.re_le_norm _

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
