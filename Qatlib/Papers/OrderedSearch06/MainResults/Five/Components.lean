/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Target
public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Even
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reflection identities and normalization of the five-query data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Five

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle


/-- Normalize a symmetric component with the common denominator. -/
def reflected (z : ℕ → ℤ) := divide 5001 denominator (evenPart z)

/-- The skew component in real units. -/
def skew := divide 5001 denominator oddPart

/-- The value at zero does not depend on the supplied coefficients. -/
theorem normalized (z : ℕ → ℤ) : reflected z 0 = 1 :=
  Certificate.normalized (by decide) rfl

/-- Both outer symmetric components use the same reflection rule. -/
theorem symmetric (z : ℕ → ℤ) : Circle.Symmetric (reflected z) := by
  apply Certificate.reflect
  intro i hi
  have hh : 5001-i.val ≠ 0 := by omega
  rw [evenPart,evenPart,ite_eq_right hi,ite_eq_right hh,
    Nat.sub_sub_self i.isLt.le,min_comm]

/-- Antisymmetry for the common middle component. Since 5001 is odd,
no nonzero displacement has to be its own mirror. -/
theorem skewed : Periods.skewChange skew := by
  refine ⟨by simp [skew,divide,oddPart],?_⟩
  intro i hi
  have hh : 5001-i.val ≠ 0 := by omega
  simp only [skew,divide,mirror_val i hi,oddPart,Nat.sub_sub_self i.isLt.le,
    ite_eq_right hi,ite_eq_right hh,min_comm (5001-i.val) i.val]
  rcases lt_or_ge i.val (5001-i.val) with ht|ht
  · rw [ite_eq_left ht,ite_eq_right (by omega : ¬5001-i.val < i.val)]
    push_cast
    ring
  · rw [ite_eq_right (not_lt.mpr ht),ite_eq_left (by omega : 5001-i.val < i.val)]
    push_cast
    ring

/-- The first skew increment equals the one forced by the Fejér input. -/
theorem initial : divide 5001 denominator first = joined (reflected leftWeight) := by
  apply Certificate.integer_match (by decide) (by decide +kernel)
  intro i hi
  rw [first,ite_eq_right hi,denominator]
  push_cast
  ring

/-- The second row preserves the first symmetric component. -/
theorem left_sum : divide 5001 denominator second = reflected leftWeight + skew := by
  ext i
  simp only [divide,reflected,skew,second,Int.cast_add,Pi.add_apply,add_div]

/-- The third row has the new symmetric component and the same skew one. -/
theorem right_sum : divide 5001 denominator third = reflected rightWeight + skew := by
  ext i
  simp only [divide,reflected,skew,third,Int.cast_add,Pi.add_apply,add_div]

end Qatlib.Papers.OrderedSearch06.MainResults.Five
