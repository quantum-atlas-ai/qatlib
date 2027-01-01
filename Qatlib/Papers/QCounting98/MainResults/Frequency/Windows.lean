/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Pair

@[expose] public section

/-!
# The strict unit-bin window and a narrower window of mass above three quarters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath

variable {P : ℕ}

open Finset
open scoped Classical

/-- A convenient explicit weakening of the two-bin guarantee. -/
theorem four_fifths : 4 / 5 ≤ 8 / pi ^ 2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]

/-- The strict window has the full two-bin mass, even when the peak lands exactly on a bin. -/
theorem whole (hP : 4 ≤ P) {φ : ℝ} (hl : 0 ≤ φ) (hu : φ ≤ 1/4)
    (E : Fin P → Prop)
    (he : ∀ z, 2 * z.val ≤ P → |(P : ℝ) * φ - z.val| < 1 → E z) :
    8 / pi ^ 2 ≤ mass φ E := by
  obtain ⟨z, w, hs, hw, hz, hw'⟩ := adjacent hP hl hu
  have heq : (w.val : ℝ) = z.val + 1 := by exact_mod_cast hs
  have ha : E z := he z (by omega) (by rw [abs_of_nonneg (sub_nonneg.mpr hz)]; linarith)
  rcases hz.eq_or_lt with h | h
  · have hk := one_mass φ E z ha
    rw [at_grid φ z h.symm] at hk
    refine le_trans ((div_le_iff₀ (by positivity : 0 < pi ^ 2)).mpr ?_) hk
    nlinarith [Real.pi_gt_three]
  have hb : E w := he w hw (by rw [abs_of_neg (sub_neg.mpr hw')]; linarith)
  exact two_mass φ E z w ha hb hs h hw'

/-- Either both neighbours are within `0.717` of the peak, or one is within `0.283`.
This margin permits a final call with the unmodified multiplicative precision. -/
theorem narrow (hP : 4 ≤ P) {φ : ℝ} (hl : 0 ≤ φ) (hu : φ ≤ 1/4)
    (E : Fin P → Prop)
    (he : ∀ z, 2 * z.val ≤ P → |(P : ℝ) * φ - z.val| ≤ 717 / 1000 → E z) :
    753 / 1000 ≤ mass φ E := by
  obtain ⟨z, w, hs, hw, hz, hw'⟩ := adjacent hP hl hu
  have heq : (w.val : ℝ) = z.val + 1 := by exact_mod_cast hs
  have one (i : Fin P) (hi : 2 * i.val ≤ P) (hd : |(P : ℝ) * φ - i.val| ≤ 283 / 1000) :
      753 / 1000 ≤ mass φ E :=
    (near_mass φ i hd).trans (one_mass φ E i (he i hi (hd.trans (by norm_num))))
  have ha := abs_of_nonneg (sub_nonneg.mpr hz)
  have hb := abs_of_neg (sub_neg.mpr hw')
  by_cases h : (P : ℝ) * φ - z.val ≤ 283 / 1000
  · exact one z (by omega) (by rwa [ha])
  by_cases h' : (w.val : ℝ) - P * φ ≤ 283 / 1000
  · exact one w hw (by rw [hb]; linarith)
  exact (show (753 : ℝ) / 1000 ≤ 4 / 5 by norm_num).trans (four_fifths.trans
    (two_mass φ E z w (he z (by omega) (by rw [ha]; linarith))
      (he w hw (by rw [hb]; linarith)) hs (by linarith) hw'))

end Qatlib.Papers.QCounting98.MainResults.Frequency
