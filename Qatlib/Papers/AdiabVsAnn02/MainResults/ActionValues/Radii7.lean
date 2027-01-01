/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Weights7
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Three positive roots for q = 7
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Directed estimates for the normalized quadratic and its three evaluations. -/
theorem radii7 {a b : ℝ} (ha : Encloses a 0.01160430589894 0.01160430589898)
    (hb : Encloses b 0.8452007462534 0.84520074625344) :
    Encloses (2*(span (39/19) a b)) 0.14172996046642 0.14172996046718 ∧
      Encloses (depth (39/19) a b a) (-1.18422222089609) (-1.18422222089596) ∧
      Encloses (depth (39/19) a b b) (-0.35062578054163) (-0.3506257805415) ∧
      Encloses (depth (39/19) a b 1) (-0.19582652679503) (-0.19582652679494) ∧
      Encloses (root (39/19) a b a) 1.24262312425375 1.2426231242542 ∧
      Encloses (root (39/19) a b b) 0.51445932632886 0.51445932632971 ∧
      Encloses (root (39/19) a b 1) 0.4243559697506 0.42435596975157 := by
  have hw : Encloses (a+b) 0.85680505215234 0.85680505215242 := by
    apply ha.plus hb <;> norm_num
  have hc : Encloses (2*(39/19)) 4.10526315789473 4.10526315789474 := by
    apply (Encloses.point 2).times (Encloses.point (39/19)) <;> norm_num
  have hf : Encloses ((2*(39/19))-3) 1.10526315789473 1.10526315789474 := by
    apply hc.minus (Encloses.point 3) <;> norm_num
  have hcw : Encloses ((39/19)*(a+b)) 1.75870510704954 1.75870510704971 := by
    apply (Encloses.point (39/19)).times hw <;> norm_num
  have hi : Encloses (((2*(39/19))-3)-((39/19)*(a+b))) (-0.65344194915498) (-0.6534419491548) := by
    apply hf.minus hcw <;> norm_num
  have hw2 : Encloses ((a+b)^2) 0.73411489739377 0.73411489739392 := by
    apply hw.square <;> norm_num
  have hg : Encloses ((((2*(39/19))-3)-((39/19)*(a+b)))+((a+b)^2)) 0.08067294823879 0.08067294823912 := by
    apply hi.plus hw2 <;> norm_num
  have hab : Encloses (a*b) 0.00980796800553 0.00980796800558 := by
    apply ha.times hb <;> norm_num
  have hs : Encloses (span (39/19) a b) 0.07086498023321 0.07086498023359 := by
    apply hg.minus hab <;> norm_num
  have hss : Encloses (2*(span (39/19) a b)) 0.14172996046642 0.14172996046718 := by
    apply (Encloses.point 2).times hs <;> norm_num
  have hja : Encloses (a+(a+b)) 0.86840935805128 0.8684093580514 := by
    apply ha.plus hw <;> norm_num
  have hta : Encloses (depth (39/19) a b a) (-1.18422222089609) (-1.18422222089596) := by
    apply hja.minus (Encloses.point (39/19)) <;> norm_num
  have hka : Encloses ((depth (39/19) a b a)^2) 1.40238226846375 1.40238226846407 := by
    apply hta.negSquare <;> norm_num
  have hna : Encloses (((depth (39/19) a b a)^2)+(2*(span (39/19) a b))) 1.54411222893017 1.54411222893125 := by
    apply hka.plus hss <;> norm_num
  have hra : Encloses (root (39/19) a b a) 1.24262312425375 1.2426231242542 := by
    apply hna.radical <;> norm_num
  have hjb : Encloses (b+(a+b)) 1.70200579840574 1.70200579840586 := by
    apply hb.plus hw <;> norm_num
  have htb : Encloses (depth (39/19) a b b) (-0.35062578054163) (-0.3506257805415) := by
    apply hjb.minus (Encloses.point (39/19)) <;> norm_num
  have hkb : Encloses ((depth (39/19) a b b)^2) 0.12293843798033 0.12293843798043 := by
    apply htb.negSquare <;> norm_num
  have hnb : Encloses (((depth (39/19) a b b)^2)+(2*(span (39/19) a b))) 0.26466839844675 0.26466839844761 := by
    apply hkb.plus hss <;> norm_num
  have hrb : Encloses (root (39/19) a b b) 0.51445932632886 0.51445932632971 := by
    apply hnb.radical <;> norm_num
  have hju : Encloses (1+(a+b)) 1.85680505215234 1.85680505215242 := by
    apply (Encloses.point 1).plus hw <;> norm_num
  have htu : Encloses (depth (39/19) a b 1) (-0.19582652679503) (-0.19582652679494) := by
    apply hju.minus (Encloses.point (39/19)) <;> norm_num
  have hku : Encloses ((depth (39/19) a b 1)^2) 0.03834802859656 0.03834802859661 := by
    apply htu.negSquare <;> norm_num
  have hnu : Encloses (((depth (39/19) a b 1)^2)+(2*(span (39/19) a b))) 0.18007798906298 0.18007798906379 := by
    apply hku.plus hss <;> norm_num
  have hru : Encloses (root (39/19) a b 1) 0.4243559697506 0.42435596975157 := by
    apply hnu.radical <;> norm_num
  exact ⟨hss,hta,htb,htu,hra,hrb,hru⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
