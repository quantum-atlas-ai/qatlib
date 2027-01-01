/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Forward
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Five queries from two symmetric vectors and one skew increment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Periods

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle


variable {n : ℕ} [NeZero n]

/-- Change the symmetric part on the third query while keeping the
skew part. Remove the skew part before the last odd grid. -/
theorem last_three (r s v : Fin n → ℝ) (hr : r 0 = 1) (hv : v 0 = 1)
    (hs : Circle.Symmetric r) (ht : skewChange s) (hu : Circle.Symmetric v) :
    matchAt 3 (v+s) (r+s) ∧ matchAt 4 v (v+s) ∧ matchAt 5 (last n) v := by
  refine ⟨?_,?_,?_⟩
  · rw [odd_iff (by decide : ¬2 ∣ 3),add_sub_add_right_eq_sub]
    exact ⟨by simp [hr,hv], fun i => by simp only [Pi.sub_apply,← hs i,← hu i]⟩
  · rw [even_iff (by decide : 2 ∣ 4),skewChange]
    simp only [Pi.sub_apply,Pi.add_apply]
    exact ⟨by linarith [ht.1],fun i hi => by linarith [ht.2 i hi]⟩
  · rw [odd_iff (by decide : ¬2 ∣ 5),← odd_iff (by decide : ¬2 ∣ 3)]
    exact (match_last v).mpr ⟨hv,hu⟩

/-- A five-query program only needs circle positivity for the four
intermediate rows. The two endpoints and all five matches are explicit. -/
theorem five (r s v : Fin n → ℝ) (hr : r 0 = 1) (hv : v 0 = 1)
    (hs : Circle.Symmetric r) (ht : skewChange s) (hu : Circle.Symmetric v)
    (h₁ : Positive (joined r)) (h₂ : Positive (r+s))
    (h₃ : Positive (v+s)) (h₄ : Positive v) : exactTIProgram n 5 := by
  obtain ⟨ha,hb,_⟩ := steps r s hr hs ht
  obtain ⟨hc,hd,he⟩ := last_three r s v hr hv hs ht hu
  refine ⟨fun t => if t = 0 then fejerCoeffs n else if t = 1 then joined r else
    if t = 2 then r+s else if t = 3 then v+s else if t = 4 then v else last n, rfl,
    (terminal_iff _).mpr rfl,?_,?_,?_⟩
  · intro t h
    obtain ⟨hl,hu'⟩ := mem_Icc.mp h
    interval_cases t
    · exact initial_zero n
    · exact (joined_zero r).trans hr
    · exact show (r+s) 0 = 1 by simp [hr,ht.1]
    · exact show (v+s) 0 = 1 by simp [hv,ht.1]
    · exact hv
    · rfl
  · intro t h
    obtain ⟨hl,hu'⟩ := mem_Icc.mp h
    interval_cases t
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  · intro t h
    obtain ⟨hl,hu'⟩ := mem_Icc.mp h
    interval_cases t
    · exact first_pos _
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact terminal_pos _

end Qatlib.Papers.OrderedSearch06.MainResults.Periods
