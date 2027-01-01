/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Target
public import Qatlib.Papers.OrderedSearch06.MainResults.Periods.Even
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two freely chosen arrays at size 605 have the required parity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Four

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- The symmetric component over the full frequency range. -/
def evenCoeffs := divide 605 denominator evenPart

/-- The freely chosen skew component over the full frequency range. -/
def oddCoeffs := divide 605 denominator oddPart

/-- Rational normalization of the common symmetric component. -/
theorem normalized : evenCoeffs 0 = 1 :=
  Certificate.normalized (by decide) (by decide +kernel)

/-- Complementary frequencies have the same symmetric coefficient. -/
theorem symmetric : Circle.Symmetric evenCoeffs := by
  apply Certificate.reflect
  intro i hi
  have hh : 605-i.val ≠ 0 := by omega
  rw [evenPart,evenPart,ite_eq_right hi,ite_eq_right hh,
    Nat.sub_sub_self i.isLt.le,min_comm]

/-- Complementary offsets have opposite skew coefficients. -/
theorem skewed : Periods.skewChange oddCoeffs := by
  refine ⟨by simp [oddCoeffs,divide,oddPart],?_⟩
  intro i hi
  have hh : 605-i.val ≠ 0 := by omega
  simp only [oddCoeffs,divide,mirror_val i hi,oddPart,Nat.sub_sub_self i.isLt.le,
    ite_eq_right hi,ite_eq_right hh,min_comm (605-i.val) i.val]
  rcases lt_or_ge i.val (605-i.val) with ht|ht
  · rw [ite_eq_left ht,ite_eq_right (by omega : ¬605-i.val < i.val)]
    push_cast
    ring
  · rw [ite_eq_right (not_lt.mpr ht),ite_eq_left (by omega : 605-i.val < i.val)]
    push_cast
    ring

end Qatlib.Papers.OrderedSearch06.MainResults.Four
