/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.AtSplit
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Displacement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Testing the decimal precision and the scope of the claimed expansion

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

/-- The reported digits agree with a four-place truncation. -/
theorem printed_truncation : leading ∈ Set.Ico (0.5782:ℝ) 0.5783 := by
  obtain ⟨hl,hu⟩ := leading_interval
  constructor <;> linarith only [hl,hu]

/-- The reported digits are more than half a unit away in the last
place. The original article specifies no convention for the last digit. -/
theorem printed_rounding : 0.00005 < |leading-0.5782| :=
  lt_of_lt_of_le (by linarith only [leading_interval.1]) (le_abs_self _)

/-- Strict half-unit tests identify the nearest decimals at four and
nine places, both without any endpoint tie. -/
theorem nearest :
    |leading-0.5783| < 0.00005 ∧ |leading-0.578262474| < 0.0000000005 := by
  obtain ⟨hl,hu⟩ := leading_interval
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith only [hl,hu]

/-- The quoted leading decimal, even with half a unit of rounding
freedom, is incompatible with the physical expansion for every second
coefficient and every constant in the claimed remainder. -/
theorem excludes_expansion {A B C : ℝ} (h : |A-0.5782| ≤ 0.00005) :
    ¬ (∀ᶠ n : ℕ in atTop,
      |bushGap n-A/(n:ℝ)^(1/3:ℝ)-B/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) := by
  intro hu
  rw [(Oscillator.necessary hu).1] at h
  exact not_lt.mpr h printed_rounding

/-- In particular the expression read as an exact decimal cannot hold
on any final interval of sizes. -/
theorem printed_remainder (B C : ℝ) :
    ¬ (∀ᶠ n : ℕ in atTop,
      |bushGap n-0.5782/(n:ℝ)^(1/3:ℝ)-B/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) :=
  excludes_expansion (by norm_num)

/-- An eventual strict numerical interval for the original finite
path minima, with the number of leaves as size parameter. -/
theorem finite_interval :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)*bushGap n ∈
      Set.Ioo (0.5782624735:ℝ) 0.5782624738 := by
  obtain ⟨hl,hu⟩ := leading_interval
  exact coefficient.eventually (Ioo_mem_nhds (by linarith only [hl]) (by linarith only [hu]))

/-- If the coefficient is corrected, any valid second term must
describe this independent limit. The leading estimates alone do not
assume or assert such a remainder bound. -/
theorem corrected_test {A B C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      |bushGap n-A/(n:ℝ)^(1/3:ℝ)-B/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) :
    A ∈ Set.Icc (0.578262473510:ℝ) 0.578262473750 ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*bushGap n-(n:ℝ)^(1/3:ℝ)*leading) atTop (𝓝 B) := by
  obtain ⟨rfl,he⟩ := Oscillator.necessary h
  exact ⟨leading_interval,he⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
