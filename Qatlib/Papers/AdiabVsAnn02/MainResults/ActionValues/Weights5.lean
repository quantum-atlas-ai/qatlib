/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Recover
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Interval
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Weights at the two wells for q = 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Exact sign tests at two rational arguments bracket the positive quartic root. -/
theorem shift5 {d : ℝ} (hd : 0 < d) (he : equation (1/13) d = 0) :
    Encloses d 0.42599959513624 0.42599959513625 := by
  have hh : (1/13) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hx := equation_bracket (l := 0.42599959513624) (r := 0.42599959513625) hh hd he
    (by norm_num [equation]) (by norm_num [equation]) (by norm_num)
  exact ⟨hx.1.le,hx.2.le⟩

/-- The two contacts for the original q = 5 potential, written in terms of its root. -/
theorem weights5 {d : ℝ} (hd : Encloses d 0.42599959513624 0.42599959513625) :
    Encloses (small (1/13) d) 0.02126703824687 0.0212670382469 ∧
      Encloses (large (1/13) d) 0.80419470264651 0.80419470264655 := by
  have ht : Encloses ((2+(1/13))-d) 1.65092348178682 1.65092348178684 := by
    apply (Encloses.point (2+(1/13))).minus hd <;> norm_num
  have hm : Encloses (center (1/13) d) 0.82546174089341 0.82546174089342 := by
    apply ht.quotient (Encloses.point 2) <;> norm_num
  have hu : Encloses (1-(center (1/13) d)) 0.17453825910658 0.17453825910659 := by
    apply (Encloses.point 1).minus hm <;> norm_num
  have hv : Encloses (2*d) 0.85199919027248 0.8519991902725 := by
    apply (Encloses.point 2).times hd <;> norm_num
  have hw : Encloses ((2*d)+1) 1.85199919027248 1.8519991902725 := by
    apply hv.plus (Encloses.point 1) <;> norm_num
  have hz : Encloses ((1-(center (1/13) d))/((2*d)+1)) 0.09424316167271 0.09424316167272 := by
    apply hu.quotient hw <;> norm_num
  have hdd : Encloses (d^2) 0.18147565505624 0.18147565505625 := by
    apply hd.square <;> norm_num
  have hp : Encloses (product (1/13) d) 0.01710283949912 0.01710283949913 := by
    apply hz.times hdd <;> norm_num
  have hmm : Encloses ((center (1/13) d)^2) 0.68138708567877 0.6813870856788 := by
    apply hm.square <;> norm_num
  have h4 : Encloses (4*(product (1/13) d)) 0.06841135799648 0.06841135799652 := by
    apply (Encloses.point 4).times hp <;> norm_num
  have hy : Encloses (((center (1/13) d)^2)-(4*(product (1/13) d))) 0.61297572768225 0.61297572768232 := by
    apply hmm.minus h4 <;> norm_num
  have hr : Encloses (distance (1/13) d) 0.78292766439962 0.78292766439967 := by
    apply hy.radical <;> norm_num
  have hn : Encloses ((center (1/13) d)-(distance (1/13) d)) 0.04253407649374 0.0425340764938 := by
    apply hm.minus hr <;> norm_num
  have ha : Encloses (small (1/13) d) 0.02126703824687 0.0212670382469 := by
    apply hn.quotient (Encloses.point 2) <;> norm_num
  have hj : Encloses ((center (1/13) d)+(distance (1/13) d)) 1.60838940529303 1.60838940529309 := by
    apply hm.plus hr <;> norm_num
  have hb : Encloses (large (1/13) d) 0.80419470264651 0.80419470264655 := by
    apply hj.quotient (Encloses.point 2) <;> norm_num
  exact ⟨ha,hb⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
