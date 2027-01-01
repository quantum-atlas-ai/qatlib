/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Testing the finite observation after Eq. (33)

Section 5 does not restate the field strength. These results refer
only to the unit-field interpretation. They distinguish the location
of the actual minimum from a sampled grid location and the separate
large-size prediction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Set QuantumSpike

namespace Numeric

/-- The true minimum is below 0.0452961 at unit field. -/
theorem minimum_lt : minimumGap 848 1 < 0.0452961 := by
  have hb : BddBelow (spikeFieldGap 848 1 '' Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  exact lt_of_le_of_lt (csInf_le hb ⟨0.3660,by constructor <;> norm_num,rfl⟩)
    pointwise.1.2

/-- On the whole rounding cell the gap is separated from its true
minimum by more than 0.0247 in physical energy units. -/
theorem cell_loss {s : ℝ} (hs : |s-0.3675| ≤ 0.00005) :
    minimumGap 848 1 + 0.0247 < spikeFieldGap 848 1 s := by
  have h := abs_le.mp hs
  have he := window (s := s) ⟨by linarith only [h.1],by linarith only [h.2]⟩
  linarith only [minimum_lt,he]

/-- No actual minimizer is within half of the displayed decimal unit. -/
theorem excludes {s : ℝ} (h : spikeFieldGap 848 1 s = minimumGap 848 1) :
    0.00005 < |s-0.3675| := by
  by_contra! he
  linarith only [h,cell_loss he]

/-- No minimizer on the interpolation interval rounds to 0.3675. -/
theorem excludes_rounding {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : spikeFieldGap 848 1 s = minimumGap 848 1) :
    ⌊10000*s+1/2⌋₊ ≠ 3675 := by
  intro he
  have hr := (Nat.floor_eq_iff (by linarith only [hs.1] : 0 ≤ 10000*s+1/2)).mp he
  norm_num at hr
  exact (excludes h).not_ge (abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩)

/-- The specified ordered minimum exists, and the exclusion applies
to an attained value at size 848. -/
theorem attained :
    ∃ s ∈ Icc (0:ℝ) 1, spikeFieldGap 848 1 s = minimumGap 848 1 ∧
      0.00005 < |s-0.3675| ∧ ⌊10000*s+1/2⌋₊ ≠ 3675 := by
  obtain ⟨s,hs,he⟩ := Tunneling.spike_attains 848 1
  exact ⟨s,hs,he,excludes he,excludes_rounding hs he⟩

end Numeric

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
