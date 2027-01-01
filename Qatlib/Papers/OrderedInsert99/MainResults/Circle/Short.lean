/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Decomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Complete Laurent criteria for two and three queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


variable [NeZero n]

theorem terminal_iff (w : Fin n → ℝ) :
    (w 0 = 1 ∧ ∀ j, (0 : Fin n) < j → w j = 0) ↔ w = last n := by
  constructor
  · rintro ⟨h₀, h⟩
    ext i
    by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      simp [he, last, h₀]
    rw [h i (Fin.lt_def.mpr (Nat.pos_of_ne_zero hi)), last, ite_eq_right hi]
  · rintro rfl
    exact ⟨by simp [last], fun j hj => ite_eq_right (Fin.lt_def.mp hj).ne'⟩

/-- There is no coefficient freedom left after one query if the second
query must already give exact readout. -/
theorem two_iff (n : ℕ) [NeZero n] :
    exactTIProgram n 2 ↔ Positive (joined (last n)) := by
  have hs : Symmetric (last n) :=
    ((match_last (last n)).mp (fun _ _ => rfl)).2
  have h := match_first_two (n := n) (v := last n)
  constructor
  · rintro ⟨q, h₀, h₂, _, hm, hp⟩
    replace h₂ := (terminal_iff _).mp h₂
    have h₁ : matchAt 1 (q 1) (q 0) := hm 1 (by decide)
    have hlast : matchAt 2 (q 2) (q 1) := hm 2 (by decide)
    rw [h₀] at h₁
    rw [h₂] at hlast
    rw [← (h (q 1) rfl hs).mp ⟨h₁, hlast⟩]
    exact hp 1 (by decide)
  · intro hp
    let v := joined (last n)
    obtain ⟨h₁,h₂⟩ := (h v rfl hs).mpr rfl
    refine ⟨fun t => if t = 0 then fejerCoeffs n else if t = 1 then v else last n,
      rfl, (terminal_iff _).mpr rfl, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact initial_zero n
      · exact joined_zero (last n)
      · rfl
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact h₁
      · exact h₂
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact first_pos _
      · exact hp
      · exact terminal_pos _

/-- A single symmetric vector and two full-circle tests are necessary
and sufficient for three queries. -/
theorem three_iff (n : ℕ) [NeZero n] :
    exactTIProgram n 3 ↔
    ∃ v : Fin n → ℝ, v 0 = 1 ∧ Symmetric v ∧ Positive v ∧ Positive (joined v) := by
  constructor
  · rintro ⟨q, h₀, h₃, _, hm, hp⟩
    replace h₃ := (terminal_iff _).mp h₃
    have h₁ : matchAt 1 (q 1) (q 0) := hm 1 (by decide)
    have h₂ : matchAt 2 (q 2) (q 1) := hm 2 (by decide)
    have hlast : matchAt 3 (q 3) (q 2) := hm 3 (by decide)
    rw [h₀] at h₁
    rw [h₃] at hlast
    obtain ⟨hv, hs⟩ := (match_last _).mp hlast
    refine ⟨q 2, hv, hs, hp 2 (by decide), ?_⟩
    rw [← (match_first_two _ _ hv hs).mp ⟨h₁,h₂⟩]
    exact hp 1 (by decide)
  · rintro ⟨v, hv, hs, hp, hp'⟩
    obtain ⟨h₁,h₂⟩ := (match_first_two (joined v) v hv hs).mpr rfl
    have h₃ := (match_last v).mpr ⟨hv, hs⟩
    refine ⟨fun t => if t = 0 then fejerCoeffs n else if t = 1 then joined v else
      if t = 2 then v else last n, rfl, (terminal_iff _).mpr rfl, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact initial_zero n
      · exact (joined_zero v).trans hv
      · exact hv
      · rfl
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact h₁
      · exact h₂
      · exact h₃
    · intro t ht
      obtain ⟨hl, hu⟩ := mem_Icc.mp ht
      interval_cases t
      · exact first_pos _
      · exact hp'
      · exact hp
      · exact terminal_pos _

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
