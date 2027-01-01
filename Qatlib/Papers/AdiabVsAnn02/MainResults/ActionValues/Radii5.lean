/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Weights5
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Three positive roots for q = 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Directed estimates for the normalized quadratic and its three evaluations. -/
theorem radii5 {a b : ℝ} (ha : Encloses a 0.02126703824687 0.0212670382469)
    (hb : Encloses b 0.80419470264651 0.80419470264655) :
    Encloses (2*(span (27/13) a b)) 0.20741972249404 0.2074197224947 ∧
      Encloses (depth (27/13) a b a) (-1.23019429778283) (-1.23019429778272) ∧
      Encloses (depth (27/13) a b b) (-0.44726663338319) (-0.44726663338307) ∧
      Encloses (depth (27/13) a b 1) (-0.2514613360297) (-0.25146133602962) ∧
      Encloses (root (27/13) a b a) 1.31179180237991 1.31179180238028 ∧
      Encloses (root (27/13) a b b) 0.63833154695021 0.63833154695084 ∧
      Encloses (root (27/13) a b 1) 0.52024275680862 0.52024275680931 := by
  have hw : Encloses (a+b) 0.82546174089338 0.82546174089345 := by
    apply ha.plus hb <;> norm_num
  have hc : Encloses (2*(27/13)) 4.15384615384615 4.15384615384616 := by
    apply (Encloses.point 2).times (Encloses.point (27/13)) <;> norm_num
  have hf : Encloses ((2*(27/13))-3) 1.15384615384615 1.15384615384616 := by
    apply hc.minus (Encloses.point 3) <;> norm_num
  have hcw : Encloses ((27/13)*(a+b)) 1.71442053877855 1.71442053877871 := by
    apply (Encloses.point (27/13)).times hw <;> norm_num
  have hi : Encloses (((2*(27/13))-3)-((27/13)*(a+b))) (-0.56057438493256) (-0.56057438493239) := by
    apply hf.minus hcw <;> norm_num
  have hw2 : Encloses ((a+b)^2) 0.68138708567872 0.68138708567885 := by
    apply hw.square <;> norm_num
  have hg : Encloses ((((2*(27/13))-3)-((27/13)*(a+b)))+((a+b)^2)) 0.12081270074616 0.12081270074646 := by
    apply hi.plus hw2 <;> norm_num
  have hab : Encloses (a*b) 0.01710283949911 0.01710283949914 := by
    apply ha.times hb <;> norm_num
  have hs : Encloses (span (27/13) a b) 0.10370986124702 0.10370986124735 := by
    apply hg.minus hab <;> norm_num
  have hss : Encloses (2*(span (27/13) a b)) 0.20741972249404 0.2074197224947 := by
    apply (Encloses.point 2).times hs <;> norm_num
  have hja : Encloses (a+(a+b)) 0.84672877914025 0.84672877914035 := by
    apply ha.plus hw <;> norm_num
  have hta : Encloses (depth (27/13) a b a) (-1.23019429778283) (-1.23019429778272) := by
    apply hja.minus (Encloses.point (27/13)) <;> norm_num
  have hka : Encloses ((depth (27/13) a b a)^2) 1.51337801029711 1.5133780102974 := by
    apply hta.negSquare <;> norm_num
  have hna : Encloses (((depth (27/13) a b a)^2)+(2*(span (27/13) a b))) 1.72079773279115 1.7207977327921 := by
    apply hka.plus hss <;> norm_num
  have hra : Encloses (root (27/13) a b a) 1.31179180237991 1.31179180238028 := by
    apply hna.radical <;> norm_num
  have hjb : Encloses (b+(a+b)) 1.62965644353989 1.62965644354 := by
    apply hb.plus hw <;> norm_num
  have htb : Encloses (depth (27/13) a b b) (-0.44726663338319) (-0.44726663338307) := by
    apply hjb.minus (Encloses.point (27/13)) <;> norm_num
  have hkb : Encloses ((depth (27/13) a b b)^2) 0.20004744133782 0.20004744133794 := by
    apply htb.negSquare <;> norm_num
  have hnb : Encloses (((depth (27/13) a b b)^2)+(2*(span (27/13) a b))) 0.40746716383186 0.40746716383264 := by
    apply hkb.plus hss <;> norm_num
  have hrb : Encloses (root (27/13) a b b) 0.63833154695021 0.63833154695084 := by
    apply hnb.radical <;> norm_num
  have hju : Encloses (1+(a+b)) 1.82546174089338 1.82546174089345 := by
    apply (Encloses.point 1).plus hw <;> norm_num
  have htu : Encloses (depth (27/13) a b 1) (-0.2514613360297) (-0.25146133602962) := by
    apply hju.minus (Encloses.point (27/13)) <;> norm_num
  have hku : Encloses ((depth (27/13) a b 1)^2) 0.0632328035178 0.06323280351785 := by
    apply htu.negSquare <;> norm_num
  have hnu : Encloses (((depth (27/13) a b 1)^2)+(2*(span (27/13) a b))) 0.27065252601184 0.27065252601255 := by
    apply hku.plus hss <;> norm_num
  have hru : Encloses (root (27/13) a b 1) 0.52024275680862 0.52024275680931 := by
    apply hnu.radical <;> norm_num
  exact ⟨hss,hta,htb,htu,hra,hrb,hru⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
