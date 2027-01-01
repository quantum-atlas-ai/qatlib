/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Weights3
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Three positive roots for q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Directed estimates for the normalized quadratic and its three evaluations. -/
theorem radii3 {a b : ℝ} (ha : Encloses a 0.05936958065637 0.05936958065642)
    (hb : Encloses b 0.70031094034062 0.70031094034068) :
    Encloses (2*(span (15/7) a b)) 0.38672956426264 0.3867295642636 ∧
      Encloses (depth (15/7) a b a) (-1.32380704120379) (-1.32380704120362) ∧
      Encloses (depth (15/7) a b b) (-0.68286568151954) (-0.68286568151936) ∧
      Encloses (depth (15/7) a b 1) (-0.38317662186016) (-0.38317662186004) ∧
      Encloses (root (15/7) a b a) 1.46259859380587 1.46259859380636 ∧
      Encloses (root (15/7) a b b) 0.92359899483463 0.92359899483529 ∧
      Encloses (root (15/7) a b 1) 0.73044773105452 0.73044773105526 := by
  have hw : Encloses (a+b) 0.75968052099699 0.7596805209971 := by
    apply ha.plus hb <;> norm_num
  have hc : Encloses (2*(15/7)) 4.28571428571428 4.28571428571429 := by
    apply (Encloses.point 2).times (Encloses.point (15/7)) <;> norm_num
  have hf : Encloses ((2*(15/7))-3) 1.28571428571428 1.28571428571429 := by
    apply hc.minus (Encloses.point 3) <;> norm_num
  have hcw : Encloses ((15/7)*(a+b)) 1.62788683070783 1.62788683070808 := by
    apply (Encloses.point (15/7)).times hw <;> norm_num
  have hi : Encloses (((2*(15/7))-3)-((15/7)*(a+b))) (-0.3421725449938) (-0.34217254499354) := by
    apply hf.minus hcw <;> norm_num
  have hw2 : Encloses ((a+b)^2) 0.57711449398225 0.57711449398243 := by
    apply hw.square <;> norm_num
  have hg : Encloses ((((2*(15/7))-3)-((15/7)*(a+b)))+((a+b)^2)) 0.23494194898845 0.23494194898889 := by
    apply hi.plus hw2 <;> norm_num
  have hab : Encloses (a*b) 0.04157716685709 0.04157716685713 := by
    apply ha.times hb <;> norm_num
  have hs : Encloses (span (15/7) a b) 0.19336478213132 0.1933647821318 := by
    apply hg.minus hab <;> norm_num
  have hss : Encloses (2*(span (15/7) a b)) 0.38672956426264 0.3867295642636 := by
    apply (Encloses.point 2).times hs <;> norm_num
  have hja : Encloses (a+(a+b)) 0.81905010165336 0.81905010165352 := by
    apply ha.plus hw <;> norm_num
  have hta : Encloses (depth (15/7) a b a) (-1.32380704120379) (-1.32380704120362) := by
    apply hja.minus (Encloses.point (15/7)) <;> norm_num
  have hka : Encloses ((depth (15/7) a b a)^2) 1.75246508234028 1.75246508234074 := by
    apply hta.negSquare <;> norm_num
  have hna : Encloses (((depth (15/7) a b a)^2)+(2*(span (15/7) a b))) 2.13919464660292 2.13919464660434 := by
    apply hka.plus hss <;> norm_num
  have hra : Encloses (root (15/7) a b a) 1.46259859380587 1.46259859380636 := by
    apply hna.radical <;> norm_num
  have hjb : Encloses (b+(a+b)) 1.45999146133761 1.45999146133778 := by
    apply hb.plus hw <;> norm_num
  have htb : Encloses (depth (15/7) a b b) (-0.68286568151954) (-0.68286568151936) := by
    apply hjb.minus (Encloses.point (15/7)) <;> norm_num
  have hkb : Encloses ((depth (15/7) a b b)^2) 0.4663055389969 0.46630553899715 := by
    apply htb.negSquare <;> norm_num
  have hnb : Encloses (((depth (15/7) a b b)^2)+(2*(span (15/7) a b))) 0.85303510325954 0.85303510326075 := by
    apply hkb.plus hss <;> norm_num
  have hrb : Encloses (root (15/7) a b b) 0.92359899483463 0.92359899483529 := by
    apply hnb.radical <;> norm_num
  have hju : Encloses (1+(a+b)) 1.75968052099699 1.7596805209971 := by
    apply (Encloses.point 1).plus hw <;> norm_num
  have htu : Encloses (depth (15/7) a b 1) (-0.38317662186016) (-0.38317662186004) := by
    apply hju.minus (Encloses.point (15/7)) <;> norm_num
  have hku : Encloses ((depth (15/7) a b 1)^2) 0.14682432354007 0.14682432354017 := by
    apply htu.negSquare <;> norm_num
  have hnu : Encloses (((depth (15/7) a b 1)^2)+(2*(span (15/7) a b))) 0.53355388780271 0.53355388780377 := by
    apply hku.plus hss <;> norm_num
  have hru : Encloses (root (15/7) a b 1) 0.73044773105452 0.73044773105526 := by
    apply hnu.radical <;> norm_num
  exact ⟨hss,hta,htb,htu,hra,hrb,hru⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
