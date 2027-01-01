/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Radii7
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Logarithm arguments for q = 7
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Positive rational bounds for both ratios of endpoint values. -/
theorem arguments7 {a b : ℝ} (ha : Encloses a 0.01160430589894 0.01160430589898)
    (hb : Encloses b 0.8452007462534 0.84520074625344) :
    Encloses ((along (39/19) a b b)/(along (39/19) a b a)) 2.80532554063847 2.80532554068312 ∧
      Encloses ((across (39/19) a b b)/(across (39/19) a b a)) 3.03824052382389 3.03824052384464 := by
  obtain ⟨hss,hta,htb,htu,hra,hrb,hru⟩ := radii7 ha hb
  have hla : Encloses (along (39/19) a b a) 0.05840090335766 0.05840090335824 := by
    apply hra.plus hta <;> norm_num
  have hlb : Encloses (along (39/19) a b b) 0.16383354578723 0.16383354578821 := by
    apply hrb.plus htb <;> norm_num
  have hl : Encloses ((along (39/19) a b b)/(along (39/19) a b a)) 2.80532554063847 2.80532554068312 := by
    apply hlb.quotient hla <;> norm_num
  have hfa : Encloses ((root (39/19) a b 1)*(root (39/19) a b a)) 0.52731454092722 0.52731454092862 := by
    apply hru.times hra <;> norm_num
  have hga : Encloses ((depth (39/19) a b 1)*(depth (39/19) a b a)) 0.23190212447144 0.23190212447158 := by
    apply htu.negatives hta <;> norm_num
  have hha : Encloses (((root (39/19) a b 1)*(root (39/19) a b a))+((depth (39/19) a b 1)*(depth (39/19) a b a))) 0.75921666539866 0.7592166654002 := by
    apply hfa.plus hga <;> norm_num
  have hia : Encloses ((((root (39/19) a b 1)*(root (39/19) a b a))+((depth (39/19) a b 1)*(depth (39/19) a b a)))+(2*(span (39/19) a b))) 0.90094662586508 0.90094662586738 := by
    apply hha.plus hss <;> norm_num
  have hja : Encloses (1-a) 0.98839569410102 0.98839569410106 := by
    apply (Encloses.point 1).minus ha <;> norm_num
  have hka : Encloses (across (39/19) a b a) 0.91152423188618 0.91152423188855 := by
    apply hia.quotient hja <;> norm_num
  have hfb : Encloses ((root (39/19) a b 1)*(root (39/19) a b b)) 0.21831388632152 0.21831388632239 := by
    apply hru.times hrb <;> norm_num
  have hgb : Encloses ((depth (39/19) a b 1)*(depth (39/19) a b b)) 0.0686618288082 0.06866182880827 := by
    apply htu.negatives htb <;> norm_num
  have hhb : Encloses (((root (39/19) a b 1)*(root (39/19) a b b))+((depth (39/19) a b 1)*(depth (39/19) a b b))) 0.28697571512972 0.28697571513066 := by
    apply hfb.plus hgb <;> norm_num
  have hib : Encloses ((((root (39/19) a b 1)*(root (39/19) a b b))+((depth (39/19) a b 1)*(depth (39/19) a b b)))+(2*(span (39/19) a b))) 0.42870567559614 0.42870567559784 := by
    apply hhb.plus hss <;> norm_num
  have hjb : Encloses (1-b) 0.15479925374656 0.1547992537466 := by
    apply (Encloses.point 1).minus hb <;> norm_num
  have hkb : Encloses (across (39/19) a b b) 2.76942985977124 2.76942985978295 := by
    apply hib.quotient hjb <;> norm_num
  have hk : Encloses ((across (39/19) a b b)/(across (39/19) a b a)) 3.03824052382389 3.03824052384464 := by
    apply hkb.quotient hka <;> norm_num
  exact ⟨hl,hk⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
