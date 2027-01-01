/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Equation
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The zero- and one-query endpoints, including the singleton list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- A singleton has the same initial and final coefficient vectors. -/
theorem singleton : PaperSDP 1 0 := by
  apply Recursion.characterization.mpr
  refine ⟨fun _ => last 1,?_,(terminal_iff _).mpr rfl,fun _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ => terminal_pos _⟩
  funext i
  fin_cases i
  norm_num [last,fejerCoeffs]

/-- The nonzero displacement at size two prevents a zero-query solution. -/
theorem not_two : ¬ PaperSDP 2 0 := by
  intro h
  obtain ⟨q,hq,hl,_⟩ := Recursion.characterization.mp h
  have he := hl.2 1 (by decide)
  rw [hq] at he
  norm_num [fejerCoeffs] at he

/-- A balanced two-position comparison already makes a complete
transition between the required endpoints. -/
theorem pair : PaperSDP 2 1 := by
  apply Recursion.characterization.mpr
  have he : matchAt 1 (last 2) (fejerCoeffs 2) := by
    rw [match_iff]
    refine ⟨(initial_zero 2).symm,?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [last,fejerCoeffs,mirrorIndex]
  refine ⟨fun t => if t = 0 then fejerCoeffs 2 else last 2,rfl,(terminal_iff _).mpr rfl,
    ?_,?_,?_⟩
  · intro t _
    dsimp only
    split
    · exact initial_zero _
    · rfl
  · intro t ht
    have h₁ : t = 1 := by have := mem_Icc.mp ht;omega
    subst t
    exact he
  · intro t _
    dsimp only
    split
    · exact first_pos _
    · exact terminal_pos _

/-- The two complementary coefficients at size three cannot obey the
odd transition identity of a one-query solution. -/
theorem not_three : ¬ PaperSDP 3 1 := by
  intro h
  obtain ⟨q,hq,hl,_,hm,_⟩ := Recursion.characterization.mp h
  have ht : matchAt 1 (q 1) (q 0) := hm 1 (by decide)
  rw [hq,(terminal_iff _).mp hl] at ht
  have he := ((match_iff 1 _ _).mp ht).2 1 (by decide)
  norm_num [last,fejerCoeffs,mirrorIndex] at he

/-- Exact characterization of the two smallest budgets. -/
theorem small [NeZero n] : (PaperSDP n 0 ↔ n ≤ 1) ∧ (PaperSDP n 1 ↔ n ≤ 2) := by
  exact ⟨⟨fun h => le_of_not_gt fun h₁ => not_two (shorter (by omega) h),
      fun he => shorter he singleton⟩,
    ⟨fun h => le_of_not_gt fun h₂ => not_three (shorter (by omega) h),
      fun he => shorter he pair⟩⟩

end Qatlib.Papers.OrderedSearch06.MainResults.General
