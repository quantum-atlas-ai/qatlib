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
# Weights at the two wells for q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Exact sign tests at two rational arguments bracket the positive quartic root. -/
theorem shift3 {d : ℝ} (hd : 0 < d) (he : equation (1/7) d = 0) :
    Encloses d 0.62349610086305 0.62349610086306 := by
  have hh : (1/7) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hx := equation_bracket (l := 0.62349610086305) (r := 0.62349610086306) hh hd he
    (by norm_num [equation]) (by norm_num [equation]) (by norm_num)
  exact ⟨hx.1.le,hx.2.le⟩

/-- The two contacts for the original q = 3 potential, written in terms of its root. -/
theorem weights3 {d : ℝ} (hd : Encloses d 0.62349610086305 0.62349610086306) :
    Encloses (small (1/7) d) 0.05936958065637 0.05936958065642 ∧
      Encloses (large (1/7) d) 0.70031094034062 0.70031094034068 := by
  have ht : Encloses ((2+(1/7))-d) 1.51936104199408 1.5193610419941 := by
    apply (Encloses.point (2+(1/7))).minus hd <;> norm_num
  have hm : Encloses (center (1/7) d) 0.75968052099704 0.75968052099705 := by
    apply ht.quotient (Encloses.point 2) <;> norm_num
  have hu : Encloses (1-(center (1/7) d)) 0.24031947900295 0.24031947900296 := by
    apply (Encloses.point 1).minus hm <;> norm_num
  have hv : Encloses (2*d) 1.2469922017261 1.24699220172612 := by
    apply (Encloses.point 2).times hd <;> norm_num
  have hw : Encloses ((2*d)+1) 2.2469922017261 2.24699220172612 := by
    apply hv.plus (Encloses.point 1) <;> norm_num
  have hz : Encloses ((1-(center (1/7) d))/((2*d)+1)) 0.10695163019183 0.10695163019185 := by
    apply hu.quotient hw <;> norm_num
  have hdd : Encloses (d^2) 0.38874738779142 0.38874738779144 := by
    apply hd.square <;> norm_num
  have hp : Encloses (product (1/7) d) 0.0415771668571 0.04157716685712 := by
    apply hz.times hdd <;> norm_num
  have hmm : Encloses ((center (1/7) d)^2) 0.57711449398233 0.57711449398235 := by
    apply hm.square <;> norm_num
  have h4 : Encloses (4*(product (1/7) d)) 0.1663086674284 0.16630866742848 := by
    apply (Encloses.point 4).times hp <;> norm_num
  have hy : Encloses (((center (1/7) d)^2)-(4*(product (1/7) d))) 0.41080582655385 0.41080582655395 := by
    apply hmm.minus h4 <;> norm_num
  have hr : Encloses (distance (1/7) d) 0.64094135968421 0.6409413596843 := by
    apply hy.radical <;> norm_num
  have hn : Encloses ((center (1/7) d)-(distance (1/7) d)) 0.11873916131274 0.11873916131284 := by
    apply hm.minus hr <;> norm_num
  have ha : Encloses (small (1/7) d) 0.05936958065637 0.05936958065642 := by
    apply hn.quotient (Encloses.point 2) <;> norm_num
  have hj : Encloses ((center (1/7) d)+(distance (1/7) d)) 1.40062188068125 1.40062188068135 := by
    apply hm.plus hr <;> norm_num
  have hb : Encloses (large (1/7) d) 0.70031094034062 0.70031094034068 := by
    apply hj.quotient (Encloses.point 2) <;> norm_num
  exact ⟨ha,hb⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
