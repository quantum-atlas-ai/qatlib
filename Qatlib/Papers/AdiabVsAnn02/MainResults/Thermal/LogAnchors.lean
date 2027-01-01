/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.LogValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Logarithmic data for the two free-energy comparisons

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

/-- Undo the dyadic scale at the smaller anchor. -/
theorem log_left :
    log (anchor false) ∈ Set.Icc (-3.602930595026588:ℝ) (-3.602930595026583) := by
  have hx : 0.871800476832 = 2^5*anchor false := by norm_num [anchor]
  have h := log_left_scale
  rw [hx,log_mul (by norm_num) (by norm_num [anchor]),log_pow] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨ha,hb⟩ := log_two_tight
  push_cast at hl hu
  constructor <;> linarith only [hl,hu,ha,hb]

/-- Undo the dyadic scale on the complement of the larger anchor. -/
theorem log_right_other :
    log (1-anchor true) ∈ Set.Icc (-1.126000929621531:ℝ) (-1.126000929621527) := by
  have hx : 1.297310702644 = 2^2*(1-anchor true) := by norm_num [anchor]
  have h := log_right_scale
  rw [hx,log_mul (by norm_num) (by norm_num [anchor]),log_pow] at h
  obtain ⟨hl,hu⟩ := h
  obtain ⟨ha,hb⟩ := log_two_tight
  push_cast at hl hu
  constructor <;> linarith only [hl,hu,ha,hb]

/-- A narrow enclosure of the smaller branch's entropy contribution. -/
theorem entropy_left : entropyTerm (anchor false) ∈
    Set.Icc (-0.12502663079443:ℝ) (-0.12502663079441) := by
  have hv : 0.972756235099 = 1-anchor false := by norm_num [anchor]
  obtain ⟨ha,hb⟩ := log_left_other
  rw [hv] at ha hb
  obtain ⟨hl,hu⟩ := log_left
  simp only [entropyTerm,anchor,Bool.false_eq_true,ite_false] at ha hb hl hu ⊢
  constructor <;> linarith only [ha,hb,hl,hu]

/-- A narrow enclosure of the larger branch's entropy contribution. -/
theorem entropy_right : entropyTerm (anchor true) ∈
    Set.Icc (-0.63008860431099:ℝ) (-0.63008860431097) := by
  obtain ⟨ha,hb⟩ := log_right_other
  obtain ⟨hl,hu⟩ := log_right_value
  simp only [entropyTerm,anchor,ite_true] at ha hb ⊢
  constructor <;> linarith only [ha,hb,hl,hu]

/-- Log odds at the low-weight trial point. -/
theorem odds_left : log (anchor false)-log (1-anchor false) ∈
    Set.Icc (-3.57530883765368:ℝ) (-3.57530883765365) := by
  have hv : 0.972756235099 = 1-anchor false := by norm_num [anchor]
  obtain ⟨ha,hb⟩ := log_left_other
  rw [hv] at ha hb
  obtain ⟨hl,hu⟩ := log_left
  constructor <;> linarith only [ha,hb,hl,hu]

/-- Log odds at the high-weight trial point. -/
theorem odds_right : log (anchor true)-log (1-anchor true) ∈
    Set.Icc (0.73395388185491:ℝ) 0.73395388185494 := by
  obtain ⟨ha,hb⟩ := log_right_other
  obtain ⟨hl,hu⟩ := log_right_value
  change _ ≤ log (anchor true) at hl
  change log (anchor true) ≤ _ at hu
  constructor <;> linarith only [ha,hb,hl,hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
