/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Digits
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Three
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Four
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Five
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Six
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The first entries of the four hypergraph series in Figure 6

Each row uses the tuple (coefficient, γ, β) from reference 19, data.csv,
commit ba3d9a56600cf102efcf9281e8e11232bce38999. The integer arguments
to Entry are decimal units of 0.0001, with angles in radians.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

/-- A maximizing angle pair and all three rounded data entries for q=3. -/
theorem row_three : Entry 2 2706 5268 2900 := by
  refine entry (F := three) three_global ?_ ?_ ?_ ?_
  · norm_num [low]
  · norm_num [high]
  · intro z hz
    refine three_bracket.phase_digits three_valid hz ?_ ?_ <;>
      norm_num [low,high,three,q,T,u,elasticity,sensitivity,A]
  · intro z hz
    refine three_bracket.mixer_digits three_valid hz ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [low,high,sine,err,three,q,X,u,elasticity,sensitivity,A]

/-- A maximizing angle pair and all three rounded data entries for q=4. -/
theorem row_four : Entry 3 2517 5489 2364 := by
  refine entry (F := four) four_global ?_ ?_ ?_ ?_
  · norm_num [low]
  · norm_num [high]
  · intro z hz
    refine four_bracket.phase_digits four_valid hz ?_ ?_ <;>
      norm_num [low,high,four,q,T,u,elasticity,sensitivity,A]
  · intro z hz
    refine four_bracket.mixer_digits four_valid hz ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [low,high,sine,err,four,q,X,u,elasticity,sensitivity,A]

/-- A maximizing angle pair and all three rounded data entries for q=5. -/
theorem row_five : Entry 4 2383 5674 2025 := by
  refine entry (F := five) five_global ?_ ?_ ?_ ?_
  · norm_num [low]
  · norm_num [high]
  · intro z hz
    refine five_bracket.phase_digits five_valid hz ?_ ?_ <;>
      norm_num [low,high,five,q,T,u,elasticity,sensitivity,A]
  · intro z hz
    refine five_bracket.mixer_digits five_valid hz ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [low,high,sine,err,five,q,X,u,elasticity,sensitivity,A]

/-- A maximizing angle pair and all three rounded data entries for q=6. -/
theorem row_six : Entry 5 2278 5832 1788 := by
  refine entry (F := six) six_global ?_ ?_ ?_ ?_
  · norm_num [low]
  · norm_num [high]
  · intro z hz
    refine six_bracket.phase_digits six_valid hz ?_ ?_ <;>
      norm_num [low,high,six,q,T,u,elasticity,sensitivity,A]
  · intro z hz
    refine six_bracket.mixer_digits six_valid hz ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [low,high,sine,err,six,q,X,u,elasticity,sensitivity,A]

/-- Simultaneous certification of all four first-layer entries. -/
theorem first_layer :
    Entry 2 2706 5268 2900 ∧ Entry 3 2517 5489 2364 ∧
    Entry 4 2383 5674 2025 ∧ Entry 5 2278 5832 1788 :=
  ⟨row_three,row_four,row_five,row_six⟩

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
