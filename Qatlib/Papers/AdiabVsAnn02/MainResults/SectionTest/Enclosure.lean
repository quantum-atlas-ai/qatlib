/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Certified
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Double
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A global enclosure of the leading coefficient in the bush gap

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

open Barriers

/-- The certified trial point is inside the central band. -/
theorem sample_bound : separation 0.20318054 ≤ 0.578262473750 := by
  convert upper_at_sample using 1
  · congr 1
    norm_num [real,den]
  norm_num [real,den]

/-- The central interval has a common lower bound at every real point. -/
theorem center_bound (hx : x ∈ Set.Icc (0.20308054:ℝ) 0.20328054) :
    0.578262473510 ≤ separation x := by
  have h := lower_middle x
  norm_num [real,den,Set.mem_Icc] at h ⊢
  apply h <;> linarith only [hx.1,hx.2]

/-- The left exclusion includes the entire negative half-line. -/
theorem exclude_left (hx : x ≤ 0.20308054) : 0.578262473920 ≤ separation x := by
  rcases le_total x (-22) with hl|hl
  · exact le_trans (by norm_num) (left_gap hl)
  have h := lower_left x
  norm_num [real,den,Set.mem_Icc] at h ⊢
  apply h <;> linarith only [hl,hx]

/-- The right exclusion is valid for arbitrarily large detuning. -/
theorem exclude_right (hx : 0.20328054 ≤ x) : 0.578262473920 ≤ separation x := by
  rcases le_total 36 x with hr|hr
  · exact le_trans (by norm_num) (right_gap hr)
  have h := lower_right x
  norm_num [real,den,Set.mem_Icc] at h ⊢
  apply h <;> linarith only [hr,hx]

/-- Integer comparisons on 53 closed intervals, two analytic tails
and a separate upper witness enclose the true global coefficient. -/
theorem leading_interval :
    leading ∈ Set.Icc (0.578262473510:ℝ) 0.578262473750 := by
  refine ⟨leading_lower ?_,(leading_upper _).trans sample_bound⟩
  intro x
  rcases le_total x 0.20308054 with hx|hx
  · exact le_trans (by norm_num) (exclude_left hx)
  rcases le_total 0.20328054 x with hy|hy
  · exact le_trans (by norm_num) (exclude_right hy)
  exact center_bound ⟨hx,hy⟩

/-- All minimizing quadratic coefficients lie within one ten-thousandth
of the tested point. No uniqueness premise is used. -/
theorem near_sample (h : separation x = leading) :
    x ∈ Set.Ioo (0.20308054:ℝ) 0.20328054 := by
  have hu := leading_interval.2
  constructor
  · by_contra! hx
    linarith only [hu,h,exclude_left hx]
  by_contra! hx
  linarith only [hu,h,exclude_right hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
