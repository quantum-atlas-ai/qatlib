/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transferring an integer elimination test to the scalar energy

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- Summing the padded rows recovers the actual finite section plus
the exact constraint term. -/
theorem row_total (P : Digits) (E : ℤ) (m : ℕ) (q : Bool) (v : List ℤ)
    (f : ℕ → ℝ) (z : ℝ) :
    ∑ j ∈ range (m+4), (row P E m q v j).bound f j z =
      P.score E (m+2) (m+1) m f+
        (if q then 2*z else 0)*restriction m v (amplitude f) := by
  simp only [row_bound,sum_add_distrib]
  rw [prefix_sum (by omega : m+2 ≤ m+4),prefix_sum (by omega : m+2 ≤ m+4),
    prefix_sum (by omega : m+1 ≤ m+4),prefix_sum (by omega : m ≤ m+4),
    restriction_amplitude,Digits.score,mul_sum]
  simp only [mul_assoc]
  ring

/-- This Boolean checks the infinite diagonal tail as well as every
pivot of the finite lower section. -/
def lowerCheck (P : Digits) (E : ℤ) (m : ℕ) (q : Bool) (v : List ℤ) :=
  decide (0 ≤ P.rateAt E (m+2)) && scan (row P E m q v) (m+4) 0 1 emptyBlock q

/-- The checker is sufficient for the real lower-section certificate
at either level. The same functional is available to both endpoints. -/
theorem checked (h : lowerCheck P E m q v = true) :
    P.sheet.Certifies m q (restriction m v) (real E) := by
  simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Digits.certifies h.1 ?_
  intro f hf he
  obtain ⟨z,hz⟩ := scan_total hf h.2
  rw [row_total] at hz
  cases q with
  | false => simpa using hz
  | true => simpa [he rfl] using hz

/-- A checked comparison gives a lower bound on the actual variational
level of the tilted quartic. -/
theorem level_lower (ha : P.lower A) (h : lowerCheck P E m q v = true) :
    real E ≤ energy q (real A) :=
  (checked h).lower (Digits.valid ha.1) (restriction_row m v) (Digits.below ha)

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
