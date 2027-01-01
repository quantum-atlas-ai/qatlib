/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshThreshold
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.GridSeeds
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact comparison of the printed parameter with a nearby rational time
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace NumericBush

/-- The point printed to three places. -/
theorem printed_time : moment 33554432000 = 0.800 := by norm_num [moment,base]

/-- A distinct nearby rational point in the physical domain. -/
theorem interior_time : moment 33559267613 ∈ Set.Ioo (0:ℝ) 1 := by
  norm_num [moment,base]

/-- At the exact decimal 0.800 the physical gap is strictly larger
than the cutoff used for the interval certificates. -/
theorem printed_above : threshold cutoff < bushGapAt 300 0.800 := by
  rw [← printed_time,← Critical.gap_eq]
  obtain ⟨u,hu,_⟩ := separated (bushHLam_isHermitian 300 1 (moment 33554432000)) (size 300)
  have he : threshold cutoff+threshold 1854497026360 < threshold 1862236354959 := by
    norm_num [threshold,cutoff,base]
  linarith only [he,high (by decide : 597 < 602) printed_first hu,
    next_low (by decide : 511 < 602) printed_second hu]

/-- At a nearby rational time the true gap is strictly below the cutoff. -/
theorem nearby_below : bushGapAt 300 (moment 33559267613) < threshold cutoff := by
  rw [← Critical.gap_eq]
  obtain ⟨u,hu,_⟩ := separated (bushHLam_isHermitian 300 1 (moment 33559267613)) (size 300)
  have he : threshold 1861720246140 = threshold cutoff+threshold 1853981008260 := by
    norm_num [threshold,cutoff,base]
  linarith only [he,low nearby_first hu,next_high (by decide : 511 < 602)
    (by decide : 599 < 602) (by decide) nearby_second hu]

/-- The actual minimum is below the common cutoff. -/
theorem minimum_below : bushGap 300 < threshold cutoff := by
  have hh := minimum_le 300 1 (Set.Ioo_subset_Icc_self interior_time)
  rw [Critical.minimum_eq,Critical.gap_eq] at hh
  exact hh.trans_lt nearby_below

/-- The displayed value is not an exact minimizer in the continuous
parameter model. This does not address the rounding convention. -/
theorem printed_strict : bushGap 300 < bushGapAt 300 0.800 :=
  minimum_below.trans printed_above

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
