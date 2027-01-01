/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Certify
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Eleven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Strict last-mixer refinement of the eleventh printed input

The test is applied to the exact four-place radians from page 38,
Table 4 of arXiv:2110.14206v3. The resulting improvement is smaller
than the resolution of Table 1. It concerns the printed angles only.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Ternary Hyper.Padding

namespace Terminal

/-- Interval for the actual maximum over the final mixer, fixing the
other twenty-one angles in the eleventh row of Table 4. -/
theorem eleventh_peak :
    0.6407999022740892879 < peak (Fin.init tableBeta) tableGamma ∧
      peak (Fin.init tableBeta) tableGamma < 0.6407999022740892880 := by
  have h : Replayed Printed.table tableBeta tableGamma := ⟨Printed.angles,Printed.replay⟩
  have hs : Signs Printed.table 10 6407999022740892879 6407999022740892880
      10000000000000000000 := by decide +kernel
  have hw := certify h (by decide) hs
  norm_num at hw ⊢
  exact hw

/-- The gain over the rounded input is strictly positive. -/
theorem eleventh_gain :
    let gain := peak (Fin.init tableBeta) tableGamma - (nuPInf tableBeta tableGamma).re
    0.0000000000469894985 < gain ∧ gain < 0.0000000000469894988 := by
  obtain ⟨hl,hu⟩ := eleventh_peak
  obtain ⟨h₁,h₂⟩ := Printed.coefficient
  dsimp only
  constructor <;> linarith

/-- A strictly better input with the same reported four-decimal
coefficient, globally optimal along the whole terminal-mixer line. -/
theorem eleventh_improved :
    ∃ β : Fin 11 → ℝ, (∀ i : Fin 10, β i.castSucc = tableBeta i.castSucc) ∧
      (nuPInf tableBeta tableGamma).re < (nuPInf β tableGamma).re ∧
      ⌊10000 * (nuPInf β tableGamma).re + 1/2⌋₊ = 6408 ∧
      ∀ θ : ℝ, (nuPInf (append (Fin.init tableBeta) θ) tableGamma).re ≤
        (nuPInf β tableGamma).re := by
  let β := Fin.init tableBeta
  refine ⟨append β (optimizer β tableGamma),?_,?_⟩
  · intro i
    rw [append,Fin.snoc_castSucc]
    rfl
  have h : (nuPInf (append β (optimizer β tableGamma)) tableGamma).re =
      peak (Fin.init tableBeta) tableGamma := attained β tableGamma
  rw [h]
  obtain ⟨hl,hu⟩ := eleventh_peak
  refine ⟨by linarith only [hl,Printed.coefficient.2],?_,upper _ _⟩
  apply (Nat.floor_eq_iff (by linarith only [hl])).mpr
  norm_num
  constructor <;> linarith only [hl,hu]

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
