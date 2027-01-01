/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Coverage
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Points
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.MeshA
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.MeshB
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.MeshC
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.MeshD
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.MeshE
public import Qatlib.Papers.AdiabVsAnn02.MainResults.PathMinima
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every minimizing time rounds to 0.4338 and the unscaled gap is tightly bracketed
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

open Matrix Finset Coherent Tunneling

namespace NumericTriple
variable {s : ℝ}

/-- All times at or below the indicated lower rounding threshold
are excluded by the first seven panels. -/
theorem left_bound (hs : s ∈ Set.Icc (0:ℝ) 0.43375) :
    threshold cap < symGapAt 3 100 s := by
  have h := append span1 (append span4 span7)
  refine closed left_seed h ?_
  norm_num [moment,base] at hs ⊢
  exact hs

/-- All times at or above the upper threshold are excluded by nine
panels covering the rest of the physical interval. -/
theorem right_bound (hs : s ∈ Set.Icc (0.43385:ℝ) 1) :
    threshold cap < symGapAt 3 100 s := by
  have h := append span8 (append span11 span14)
  refine closed right_seed h ?_
  norm_num [moment,base] at hs ⊢
  exact hs

/-- A finer mesh gives a uniform lower bound even within the narrow
avoided crossing. -/
theorem middle_bound (hs : s ∈ Set.Icc (0.43375:ℝ) 0.43385) :
    threshold floorValue < symGapAt 3 100 s := by
  have a := append span17 (append span20 (append span23 span26))
  have b := append span29 (append span32 (append span35 span38))
  have c := append span39 (append span42 (append span45 span48))
  refine closed center_seed (append a (append b c)) ?_
  norm_num [moment,base] at hs ⊢
  exact hs

/-- Every minimizing interpolation value rounds to the four places
reported on page seven. -/
theorem rounded (hs : s ∈ Set.Icc (0:ℝ) 1) (he : symGapAt 3 100 s = symGap 3 100) :
    s ∈ Set.Ioo (0.43375:ℝ) 0.43385 := by
  have hh := he.trans_lt minimum_upper
  exact ⟨lt_of_not_ge (fun h => hh.not_ge (left_bound ⟨hs.1,h⟩).le),
    lt_of_not_ge (fun h => hh.not_ge (right_bound ⟨h,hs.2⟩).le)⟩

/-- The actual minimum for q = 3 and n = 100 in the stated unscaled
Hamiltonian lies strictly between the two numerical bounds. -/
theorem minimum_interval :
    symGap 3 100 ∈ Set.Ioo (0.000016249:ℝ) 0.000016260 := by
  obtain ⟨s,hs,he⟩ := symmetric_attains 3 100
  have hh := (middle_bound (Set.Ioo_subset_Icc_self (rounded hs he))).trans_eq he
  exact ⟨lt_trans (by norm_num [threshold,floorValue,base]) hh,
    minimum_upper.trans (by norm_num [threshold,cap,base])⟩

/-- Substituting the printed scalar directly overestimates the
continuous minimum by more than five orders of magnitude. -/
theorem decimal_substitution :
    100000 * symGap 3 100 < symGapAt 3 100 0.4338 := by
  linarith only [minimum_interval.2,printed_gap.1]

/-- There is a minimizing time in the rounding bin, distinct from the
exact displayed value. -/
theorem attained_in_bin :
    ∃ s ∈ Set.Ioo (0.43375:ℝ) 0.43385, s ≠ 0.4338 ∧ symGapAt 3 100 s = symGap 3 100 := by
  obtain ⟨s,hs,he⟩ := symmetric_attains 3 100
  refine ⟨s,rounded hs he,?_,he⟩
  rintro rfl
  linarith only [he,printed_gap.1,minimum_interval.2]

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
