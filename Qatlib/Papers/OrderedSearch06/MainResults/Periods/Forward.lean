/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Even
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A four-query Laurent program from two free coefficient arrays
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Periods

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle
open Finset
variable {n t : ℕ} [NeZero n]

/-- The four alternating-grid constraints reduce to the forced first
skew term, the free symmetric entries and a free skew increment. -/
theorem steps (r s : Fin n → ℝ) (hr : r 0 = 1)
    (hs : Circle.Symmetric r) (ht : skewChange s) :
    matchAt 1 (joined r) (fejerCoeffs n) ∧
      matchAt 2 (r+s) (joined r) ∧
      matchAt 3 (last n+s) (r+s) ∧
      matchAt 4 (last n) (last n+s) := by
  obtain ⟨h₁,h₂⟩ := (match_first_two (joined r) r hr hs).mpr rfl
  refine ⟨h₁,add (dvd_refl 2) ht h₂,?_,?_⟩
  · rw [odd_iff (by decide : ¬2 ∣ 3),add_sub_add_right_eq_sub]
    have hm : Circle.Symmetric (last n) :=
      ((match_last _).mp (fun _ _ => rfl)).2
    exact ⟨by simp [hr,last],fun i => by simp only [Pi.sub_apply,← hs i,← hm i]⟩
  · rw [even_iff (by decide : 2 ∣ 4)]
    rw [skewChange]
    simp only [Pi.sub_apply,Pi.add_apply]
    exact ⟨by linarith [ht.1],fun i hi => by linarith [ht.2 i hi]⟩

/-- Full-circle positivity at exactly the three intermediate stages
suffices to produce a normalized exact four-query program. -/
theorem build (r s : Fin n → ℝ) (hr : r 0 = 1)
    (hs : Circle.Symmetric r) (ht : skewChange s)
    (h₁ : Positive (joined r)) (h₂ : Positive (r+s)) (h₃ : Positive (last n+s)) :
    exactTIProgram n 4 := by
  obtain ⟨ha,hb,hc,hd⟩ := steps r s hr hs ht
  refine ⟨fun t => if t = 0 then fejerCoeffs n else if t = 1 then joined r else
    if t = 2 then r+s else if t = 3 then last n+s else last n, rfl,
    (terminal_iff _).mpr rfl,?_,?_,?_⟩
  · intro t h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    interval_cases t
    · exact initial_zero n
    · exact (joined_zero r).trans hr
    · exact show (r+s) 0 = 1 by simp [hr,ht.1]
    · exact show (last n+s) 0 = 1 by simp [last,ht.1]
    · rfl
  · intro t h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    interval_cases t
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro t h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    interval_cases t
    · exact first_pos _
    · exact h₁
    · exact h₂
    · exact h₃
    · exact terminal_pos _

end Qatlib.Papers.OrderedSearch06.MainResults.Periods
