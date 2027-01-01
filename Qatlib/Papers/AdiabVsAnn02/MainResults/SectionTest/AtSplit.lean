/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.FixedPoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Enclosure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Comparison with evaluation exactly at the bifurcation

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

open Bifurcation

/-- The scaled gap at the bifurcation has its own coefficient, distinct
from the coefficient of the minimum taken over the physical path. -/
theorem critical_interval : splitting 0 ∈ Set.Icc (0.580384090190:ℝ) 0.580384090400 := by
  have hh : separation (real 0) = splitting 0 := by simp [separation_eq,time,real]
  rw [← hh]
  constructor
  · convert lower_at_zero using 1
    norm_num [real,den]
  convert upper_at_zero using 1
  norm_num [real,den]

/-- The scaling limit at the critical time is between 0.366 and 0.368
percent larger than at the true minimum. -/
theorem ratio_interval :
    splitting 0/leading ∈ Set.Ioo (1.00366:ℝ) 1.00368 := by
  obtain ⟨hl,hu⟩ := leading_interval
  obtain ⟨ha,hb⟩ := critical_interval
  constructor
  · rw [lt_div_iff₀ leading_pos]
    linarith only [ha,hu]
  rw [div_lt_iff₀ leading_pos]
  linarith only [hl,hb]

/-- This strict ratio comparison applies to the finite matrices
eventually, independent of a choice of optimizing time. -/
theorem ratio_eventually :
    ∀ᶠ n in atTop, bushGapAt n critical/bushGap n ∈ Set.Ioo (1.00366:ℝ) 1.00368 := by
  exact ratio.eventually (Ioo_mem_nhds ratio_interval.1 ratio_interval.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
