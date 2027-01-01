/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Radii5
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Logarithm arguments for q = 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Positive rational bounds for both ratios of endpoint values. -/
theorem arguments5 {a b : ℝ} (ha : Encloses a 0.02126703824687 0.0212670382469)
    (hb : Encloses b 0.80419470264651 0.80419470264655) :
    Encloses ((along (27/13) a b b)/(along (27/13) a b a)) 2.34155339074834 2.34155339077131 ∧
      Encloses ((across (27/13) a b b)/(across (27/13) a b a)) 2.71753281766537 2.71753281767669 := by
  obtain ⟨hss,hta,htb,htu,hra,hrb,hru⟩ := radii5 ha hb
  have hla : Encloses (along (27/13) a b a) 0.08159750459708 0.08159750459756 := by
    apply hra.plus hta <;> norm_num
  have hlb : Encloses (along (27/13) a b b) 0.19106491356702 0.19106491356777 := by
    apply hrb.plus htb <;> norm_num
  have hl : Encloses ((along (27/13) a b b)/(along (27/13) a b a)) 2.34155339074834 2.34155339077131 := by
    apply hlb.quotient hla <;> norm_num
  have hfa : Encloses ((root (27/13) a b 1)*(root (27/13) a b a)) 0.68245018362907 0.68245018363018 := by
    apply hru.times hra <;> norm_num
  have hga : Encloses ((depth (27/13) a b 1)*(depth (27/13) a b a)) 0.30934630169646 0.30934630169659 := by
    apply htu.negatives hta <;> norm_num
  have hha : Encloses (((root (27/13) a b 1)*(root (27/13) a b a))+((depth (27/13) a b 1)*(depth (27/13) a b a))) 0.99179648532553 0.99179648532677 := by
    apply hfa.plus hga <;> norm_num
  have hia : Encloses ((((root (27/13) a b 1)*(root (27/13) a b a))+((depth (27/13) a b 1)*(depth (27/13) a b a)))+(2*(span (27/13) a b))) 1.19921620781957 1.19921620782147 := by
    apply hha.plus hss <;> norm_num
  have hja : Encloses (1-a) 0.9787329617531 0.97873296175313 := by
    apply (Encloses.point 1).minus ha <;> norm_num
  have hka : Encloses (across (27/13) a b a) 1.22527416024847 1.22527416025046 := by
    apply hia.quotient hja <;> norm_num
  have hfb : Encloses ((root (27/13) a b 1)*(root (27/13) a b b)) 0.33208736374328 0.33208736374406 := by
    apply hru.times hrb <;> norm_num
  have hgb : Encloses ((depth (27/13) a b 1)*(depth (27/13) a b b)) 0.11247026519197 0.11247026519205 := by
    apply htu.negatives htb <;> norm_num
  have hhb : Encloses (((root (27/13) a b 1)*(root (27/13) a b b))+((depth (27/13) a b 1)*(depth (27/13) a b b))) 0.44455762893525 0.44455762893611 := by
    apply hfb.plus hgb <;> norm_num
  have hib : Encloses ((((root (27/13) a b 1)*(root (27/13) a b b))+((depth (27/13) a b 1)*(depth (27/13) a b b)))+(2*(span (27/13) a b))) 0.65197735142929 0.65197735143081 := by
    apply hhb.plus hss <;> norm_num
  have hjb : Encloses (1-b) 0.19580529735345 0.19580529735349 := by
    apply (Encloses.point 1).minus hb <;> norm_num
  have hkb : Encloses (across (27/13) a b b) 3.32972274111801 3.32972274112646 := by
    apply hib.quotient hjb <;> norm_num
  have hk : Encloses ((across (27/13) a b b)/(across (27/13) a b a)) 2.71753281766537 2.71753281767669 := by
    apply hkb.quotient hka <;> norm_num
  exact ⟨hl,hk⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
