/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.LogSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Certified logarithms at the two comparison points

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- A rational enclosure of the common scale adjustment. -/
theorem log_two_tight :
    log 2 ∈ Set.Icc (0.6931471805599452:ℝ) 0.6931471805599454 := by
  have h := log_test (X:=2) (L:=0.6931471805599452)
    (H:=0.6931471805599454) (n:=18) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Logarithm at the smaller anchor after multiplication by 2⁵. -/
theorem log_left_scale :
    log 0.871800476832 ∈ Set.Icc (-0.137194692226859:ℝ) (-0.137194692226858) := by
  have h := log_test (X:=0.871800476832) (L:=-0.137194692226859)
    (H:=-0.137194692226858) (n:=8) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Logarithm of the complement of the smaller anchor. -/
theorem log_left_other :
    log 0.972756235099 ∈ Set.Icc (-0.027621757372918:ℝ) (-0.027621757372917) := by
  have h := log_test (X:=0.972756235099) (L:=-0.027621757372918)
    (H:=-0.027621757372917) (n:=5) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Logarithm at the larger anchor. -/
theorem log_right_value :
    log 0.675672324339 ∈ Set.Icc (-0.392047047766605:ℝ) (-0.392047047766604) := by
  have h := log_test (X:=0.675672324339) (L:=-0.392047047766605)
    (H:=-0.392047047766604) (n:=12) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Logarithm of the complement of the larger anchor after scaling by four. -/
theorem log_right_scale :
    log 1.297310702644 ∈ Set.Icc (0.260293431498361:ℝ) 0.260293431498362 := by
  have h := log_test (X:=1.297310702644) (L:=0.260293431498361)
    (H:=0.260293431498362) (n:=10) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
