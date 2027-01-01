/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushGrowth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A short rational trial controlling both low levels at a reference detuning

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

open Hermite.NumberData

/-- A reference detuning at which a control on the *absolute* energy is available. -/
def sample : ℝ := 0.20318054

/-- The reference is in the same band as the optimizer. -/
theorem sample_band : Band sample := by norm_num [Band,sample]

/-- A ten-entry factorial trial suffices for the auxiliary absolute bound. -/
theorem sample_low : energy false sample ≤ -0.11 := by
  have h : energy false (real 203180540000) ≤ real (-110000000000) :=
    Digits.ceiling (P := ⟨200000000000,480171776888,-6549158763428,1704059714519,1848223573759⟩)
      (m := 10) (v := [6463378,-4937941,3012864,-1236080,421827,-115081,26462,-5030,782,-93])
      (w := []) (by decide +kernel) (by decide +kernel) (SectionTest.spare (by decide +kernel))
  convert h using 1
  · congr 1
    norm_num [real,den,sample]
  norm_num [real,den]

/-- This separates the second energy from the translated third-level barrier
without requiring a fitted ground energy. -/
theorem sample_high : energy true sample ≤ 0.47 := by
  have h : separation sample ≤ 0.578262473750 := SectionTest.sample_bound
  unfold Hermite.separation at h
  linarith only [sample_low,h]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
