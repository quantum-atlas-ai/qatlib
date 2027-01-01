/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact greedy solution after three queries for four positions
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



theorem uniform (n t : ℕ) [NeZero n] (c : ℝ)
    (h : ∀ p ∈ modes n t, value n t p = c) : prob n t = 1 := by
  have he := active_energy n t
  have hs := active_sum n t
  rw [sum_congr rfl (g := fun _ => c ^ 2) (fun p hp => by rw [h p hp]),
    sum_const, count, nsmul_eq_mul] at he
  rw [sum_congr rfl (g := fun _ => c) h, sum_const, count, nsmul_eq_mul] at hs
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [probability, ← hs, div_eq_iff hn.ne']
  linarith only [congrArg (fun x : ℝ => (n:ℝ) * x) he]

theorem symmetry_two (p : Idx 4) : value 4 2 (reflect 4 4 p) = value 4 2 p := by
  have h₀ : value 4 2 0 = total 4 1 / 4 := by
    simpa using (fixed_value (n := 4) 1 0 (by decide) (by decide))
  have h₄ : value 4 2 4 = total 4 1 / 4 := by
    simpa using (fixed_value (n := 4) 1 4 (by decide) (by decide))
  have cases : ∀ p : Idx 4,
      ((reflect 4 4 p).val%2 ≠ 2%2 ∧ p.val%2 ≠ 2%2) ∨
      reflect 4 4 p = p ∨ (reflect 4 4 p = 0 ∧ p = 4) ∨ (reflect 4 4 p = 4 ∧ p = 0) := by
    decide +kernel
  rcases cases p with ⟨ha, hb⟩|he|⟨ha, hb⟩|⟨ha, hb⟩
  · rw [inactive _ _ ha, inactive _ _ hb]
  · rw [he]
  · rw [ha, hb, h₀, h₄]
  · rw [ha, hb, h₀, h₄]

theorem symmetry_three (p : Idx 4) (hp : p ∈ modes 4 3) :
    value 4 3 p = value 4 3 1 := by
  have h₃ : value 4 3 3 = value 4 3 1 := reflected_value 4 2 symmetry_two 1
  have h₇ : value 4 3 7 = value 4 3 1 := even 4 3 1
  have h₅ : value 4 3 5 = value 4 3 3 := even 4 3 3
  have cases : ∀ p ∈ modes 4 3, p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by decide +kernel
  rcases cases p hp with rfl|rfl|rfl|rfl
  · rfl
  · exact h₃
  · exact h₅.trans h₃
  · exact h₇

/-- The exact output follows from two reflection symmetries. This does
not use any rounded success probabilities. -/
theorem four_exact (t : ℕ) (ht : 3 ≤ t) : ExactStage 4 t (schedule 4) :=
  (fixed_iff 4 t).mp (stays_one _ _ (uniform 4 3 _ symmetry_three) _ ht)

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
