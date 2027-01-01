/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Radii3
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Logarithm arguments for q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Positive rational bounds for both ratios of endpoint values. -/
theorem arguments3 {a b : ℝ} (ha : Encloses a 0.05936958065637 0.05936958065642)
    (hb : Encloses b 0.70031094034062 0.70031094034068) :
    Encloses ((along (15/7) a b b)/(along (15/7) a b a)) 1.73449542713983 1.73449542715414 ∧
      Encloses ((across (15/7) a b b)/(across (15/7) a b a)) 2.11614081156795 2.11614081157503 := by
  obtain ⟨hss,hta,htb,htu,hra,hrb,hru⟩ := radii3 ha hb
  have hla : Encloses (along (15/7) a b a) 0.13879155260208 0.13879155260274 := by
    apply hra.plus hta <;> norm_num
  have hlb : Encloses (along (15/7) a b b) 0.24073331331509 0.24073331331593 := by
    apply hrb.plus htb <;> norm_num
  have hl : Encloses ((along (15/7) a b b)/(along (15/7) a b a)) 1.73449542713983 1.73449542715414 := by
    apply hlb.quotient hla <;> norm_num
  have hfa : Encloses ((root (15/7) a b 1)*(root (15/7) a b a)) 1.06835182428902 1.06835182429047 := by
    apply hru.times hra <;> norm_num
  have hga : Encloses ((depth (15/7) a b 1)*(depth (15/7) a b a)) 0.50725191004293 0.50725191004317 := by
    apply htu.negatives hta <;> norm_num
  have hha : Encloses (((root (15/7) a b 1)*(root (15/7) a b a))+((depth (15/7) a b 1)*(depth (15/7) a b a))) 1.57560373433195 1.57560373433364 := by
    apply hfa.plus hga <;> norm_num
  have hia : Encloses ((((root (15/7) a b 1)*(root (15/7) a b a))+((depth (15/7) a b 1)*(depth (15/7) a b a)))+(2*(span (15/7) a b))) 1.96233329859459 1.96233329859724 := by
    apply hha.plus hss <;> norm_num
  have hja : Encloses (1-a) 0.94063041934358 0.94063041934363 := by
    apply (Encloses.point 1).minus ha <;> norm_num
  have hka : Encloses (across (15/7) a b a) 2.08618949402455 2.08618949402749 := by
    apply hia.quotient hja <;> norm_num
  have hfb : Encloses ((root (15/7) a b 1)*(root (15/7) a b b)) 0.67464079018119 0.67464079018236 := by
    apply hru.times hrb <;> norm_num
  have hgb : Encloses ((depth (15/7) a b 1)*(depth (15/7) a b b)) 0.26165816502874 0.2616581650289 := by
    apply htu.negatives htb <;> norm_num
  have hhb : Encloses (((root (15/7) a b 1)*(root (15/7) a b b))+((depth (15/7) a b 1)*(depth (15/7) a b b))) 0.93629895520993 0.93629895521126 := by
    apply hfb.plus hgb <;> norm_num
  have hib : Encloses ((((root (15/7) a b 1)*(root (15/7) a b b))+((depth (15/7) a b 1)*(depth (15/7) a b b)))+(2*(span (15/7) a b))) 1.32302851947257 1.32302851947486 := by
    apply hhb.plus hss <;> norm_num
  have hjb : Encloses (1-b) 0.29968905965932 0.29968905965938 := by
    apply (Encloses.point 1).minus hb <;> norm_num
  have hkb : Encloses (across (15/7) a b b) 4.41467072897587 4.41467072898441 := by
    apply hib.quotient hjb <;> norm_num
  have hk : Encloses ((across (15/7) a b b)/(across (15/7) a b a)) 2.11614081156795 2.11614081157503 := by
    apply hkb.quotient hka <;> norm_num
  exact ⟨hl,hk⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
