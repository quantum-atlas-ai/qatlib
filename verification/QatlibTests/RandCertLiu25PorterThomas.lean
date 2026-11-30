/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RandCertLiu25.MainResults.PorterThomasMoments
import Mathlib.Tactic.NormNum

open MeasureTheory Set Qatlib.Papers.RandCertLiu25.MainResults

set_option warningAsError true

namespace QatlibTests.RandCertLiu25PorterThomas

example : porterThomasFrequencyMoment 8 3 = 3 / 256 := by
  rw [porter_thomas_frequency_moment_eq (by norm_num : (0 : ℝ) < 8)]
  norm_num [Nat.factorial]

example : porterThomasSamplingMoment 8 2 = 3 / 32 := by
  rw [porter_thomas_sampling_moment_eq (by norm_num : (0 : ℝ) < 8)]
  norm_num [Nat.factorial]

example :
    (∫ p : ℝ in Ioi 0, 8 * porterThomasFrequencyDensity 8 p * p ^ 2) = 1 / 4 := by
  rw [porter_thomas_collision_mass_eq (by norm_num : (0 : ℝ) < 8)]
  norm_num

example :
    -Real.logb 2 (∫ p : ℝ in Ioi 0, 8 * porterThomasFrequencyDensity 8 p * p ^ 2) = 2 := by
  have h := porter_thomas_collision_entropy_eq 3
  norm_num at h
  exact h

end QatlibTests.RandCertLiu25PorterThomas
