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
# Weights at the two wells for q = 7
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Exact sign tests at two rational arguments bracket the positive quartic root. -/
theorem shift7 {d : ℝ} (hd : 0 < d) (he : equation (1/19) d = 0) :
    Encloses d 0.3390214746426 0.33902147464261 := by
  have hh : (1/19) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hx := equation_bracket (l := 0.3390214746426) (r := 0.33902147464261) hh hd he
    (by norm_num [equation]) (by norm_num [equation]) (by norm_num)
  exact ⟨hx.1.le,hx.2.le⟩

/-- The two contacts for the original q = 7 potential, written in terms of its root. -/
theorem weights7 {d : ℝ} (hd : Encloses d 0.3390214746426 0.33902147464261) :
    Encloses (small (1/19) d) 0.01160430589894 0.01160430589898 ∧
      Encloses (large (1/19) d) 0.8452007462534 0.84520074625344 := by
  have ht : Encloses ((2+(1/19))-d) 1.71361010430475 1.71361010430477 := by
    apply (Encloses.point (2+(1/19))).minus hd <;> norm_num
  have hm : Encloses (center (1/19) d) 0.85680505215237 0.85680505215239 := by
    apply ht.quotient (Encloses.point 2) <;> norm_num
  have hu : Encloses (1-(center (1/19) d)) 0.14319494784761 0.14319494784763 := by
    apply (Encloses.point 1).minus hm <;> norm_num
  have hv : Encloses (2*d) 0.6780429492852 0.67804294928522 := by
    apply (Encloses.point 2).times hd <;> norm_num
  have hw : Encloses ((2*d)+1) 1.6780429492852 1.67804294928522 := by
    apply hv.plus (Encloses.point 1) <;> norm_num
  have hz : Encloses ((1-(center (1/19) d))/((2*d)+1)) 0.08533449510848 0.0853344951085 := by
    apply hu.quotient hw <;> norm_num
  have hdd : Encloses (d^2) 0.11493556026884 0.11493556026885 := by
    apply hd.square <;> norm_num
  have hp : Encloses (product (1/19) d) 0.00980796800555 0.00980796800556 := by
    apply hz.times hdd <;> norm_num
  have hmm : Encloses ((center (1/19) d)^2) 0.73411489739382 0.73411489739386 := by
    apply hm.square <;> norm_num
  have h4 : Encloses (4*(product (1/19) d)) 0.0392318720222 0.03923187202224 := by
    apply (Encloses.point 4).times hp <;> norm_num
  have hy : Encloses (((center (1/19) d)^2)-(4*(product (1/19) d))) 0.69488302537158 0.69488302537166 := by
    apply hmm.minus h4 <;> norm_num
  have hr : Encloses (distance (1/19) d) 0.83359644035443 0.83359644035448 := by
    apply hy.radical <;> norm_num
  have hn : Encloses ((center (1/19) d)-(distance (1/19) d)) 0.02320861179789 0.02320861179796 := by
    apply hm.minus hr <;> norm_num
  have ha : Encloses (small (1/19) d) 0.01160430589894 0.01160430589898 := by
    apply hn.quotient (Encloses.point 2) <;> norm_num
  have hj : Encloses ((center (1/19) d)+(distance (1/19) d)) 1.6904014925068 1.69040149250687 := by
    apply hm.plus hr <;> norm_num
  have hb : Encloses (large (1/19) d) 0.8452007462534 0.84520074625344 := by
    apply hj.quotient (Encloses.point 2) <;> norm_num
  exact ⟨ha,hb⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
