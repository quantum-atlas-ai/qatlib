/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Threshold
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two distinct rational test times for the original 100-bit problem
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

open Matrix Finset Coherent Tunneling

namespace NumericTriple

/-- The exact printed decimal in the common rational units. -/
theorem exact_time : moment 298105090080768 = 0.4338 := by
  norm_num [moment,base]

/-- The nearby comparison point is on the physical path. -/
theorem nearby_time : moment 298117629111295 ∈ Set.Ioo (0:ℝ) 1 := by
  norm_num [moment,base]

/-- The literal four-place parameter has a gap greater than four
in the original unscaled Hamiltonian. -/
theorem printed_gap : symGapAt 3 100 0.4338 ∈ Set.Ioo (4.496:ℝ) 4.497 := by
  rw [← exact_time]
  obtain ⟨v,hv,_⟩ := separated (symH_isHermitian 3 100 (moment 298105090080768))
    (by rw [Fintype.card_fin];decide)
  have hh := high (by decide : 100 < 101) printed_high hv
  have hl := low printed_low hv
  have hb := next_low (by decide : 51 < 101) printed_second hv
  have hu := next_high (by decide : 51 < 101) (by decide : 92 < 101) (by decide) printed_upper hv
  have he : (4.496:ℝ)+threshold 146000229483522817737 < threshold 146006408753026822493 ∧
      threshold 146006408753026822499 < threshold 146000229483522817731+4.497 :=
    by norm_num [threshold,base]
  exact ⟨by linarith only [he.1,hh,hb],by linarith only [he.2,hl,hu]⟩

/-- At a nearby point the physical gap lies strictly below the chosen cap. -/
theorem nearby_gap : symGapAt 3 100 (moment 298117629111295) < threshold cap := by
  obtain ⟨v,hv,_⟩ := separated (symH_isHermitian 3 100 (moment 298117629111295))
    (by rw [Fintype.card_fin];decide)
  have he : threshold 146005200660793472764 = threshold 146005200638447136370+threshold cap :=
    by norm_num [threshold,base,cap]
  linarith only [he,low nearby_low hv,next_high (by decide : 34 < 101)
    (by decide : 100 < 101) (by decide) nearby_upper hv]

/-- Any physical time supplies a variational upper bound on the minimum. -/
theorem minimum_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    symGap 3 100 ≤ symGapAt 3 100 s := by
  have he : symGapAt 3 100 s ∈ symGapAt 3 100 '' Set.Icc (0:ℝ) 1 := ⟨s,hs,rfl⟩
  refine csInf_le ?_ he
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact lowTwoGapD_nonneg _ _

/-- The actual minimum is below the upper threshold. -/
theorem minimum_upper : symGap 3 100 < threshold cap :=
  (minimum_le (Set.Ioo_subset_Icc_self nearby_time)).trans_lt nearby_gap

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
