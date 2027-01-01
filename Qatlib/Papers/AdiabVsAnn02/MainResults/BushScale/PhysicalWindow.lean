/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Coverage
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.PhysicalPoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshA
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshB
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshC
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshD
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshE
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshF
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshG
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshH
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every global minimum of the physical n = 300 gap rounds to 0.800

This comparison concerns the physical ordered eigenvalues over the entire
closed interpolation interval. It does not use the displayed polyline.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace NumericBush
variable {s : ℝ}

/-- The left thirty panels exclude all physical times at or below 0.7995. -/
theorem left_excluded (hs : s ∈ Set.Icc (0:ℝ) 0.7995) :
    threshold cutoff < bushGapAt 300 s := by
  have h := append span1 (append span4 (append span7 (append span10 (append span13 (append span16 (append span19 (append span22 (append span25 (span28)))))))))
  rw [← Critical.gap_eq]
  refine closed left_start h ?_
  norm_num [moment,base] at hs ⊢
  exact hs

/-- The right twenty-four panels exclude all physical times at or above 0.8005. -/
theorem right_excluded (hs : s ∈ Set.Icc (0.8005:ℝ) 1) :
    threshold cutoff < bushGapAt 300 s := by
  have h := append span31 (append span34 (append span37 (append span40 (append span43 (append span46 (append span49 (span52)))))))
  rw [← Critical.gap_eq]
  refine closed right_start h ?_
  norm_num [moment,base] at hs ⊢
  exact hs

/-- Every minimizing time of the original ordered spectral gap for
300 ordinary bits rounds to 0.800, but none equals 0.800 exactly. -/
theorem rounded (hs : s ∈ Set.Icc (0:ℝ) 1) (he : bushGapAt 300 s = bushGap 300) :
    s ∈ Set.Ioo (0.7995:ℝ) 0.8005 ∧ s ≠ 0.800 := by
  have hh := he.trans_lt minimum_below
  refine ⟨⟨lt_of_not_ge (fun h => hh.not_ge (left_excluded ⟨hs.1,h⟩).le),
    lt_of_not_ge (fun h => hh.not_ge (right_excluded ⟨h,hs.2⟩).le)⟩,?_⟩
  rintro rfl
  exact printed_strict.ne he.symm

/-- The open rounding bin contains a true global minimizer strictly
away from the exact displayed decimal. -/
theorem exists_minimum :
    ∃ s ∈ Set.Ioo (0.7995:ℝ) 0.8005, s ≠ 0.800 ∧ bushGapAt 300 s = bushGap 300 := by
  obtain ⟨s,hs,he⟩ := original_bush_attains 300
  exact ⟨s,(rounded hs he).1,(rounded hs he).2,he⟩

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
