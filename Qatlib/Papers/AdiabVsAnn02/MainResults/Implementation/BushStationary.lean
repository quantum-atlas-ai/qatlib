/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushFit
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Enclosure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first variation at an interior minimizing detuning vanishes

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Every scalar minimizer is strictly inside the common band. -/
theorem in_band (ha : separation a = leading) : Band a := by
  obtain ⟨hl,hu⟩ := SectionTest.near_sample ha
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

/-- No nonzero first variation is compatible with minimality and the
quadratic upper comparison. -/
theorem Fit.stationary (h : Fit a r) (ha : separation a = leading) : r = 0 := by
  obtain ⟨hl,hu⟩ := SectionTest.near_sample ha
  rcases lt_trichotomy r 0 with hr|hr|hr
  · obtain ⟨d,hd,hh⟩ := exists_between (show (0:ℝ) < min (-r/6) 0.0000001 from
      lt_min (by linarith only [hr]) (by norm_num))
    obtain ⟨hs,hc⟩ := lt_min_iff.mp hh
    have hb : Band (a+d) := ⟨by linarith only [hl,hd],by linarith only [hu,hc]⟩
    have ht := h.upper hb (by linarith only [hd])
    have hx := mul_neg_of_pos_of_neg hd (show r+6*d < 0 by linarith only [hs])
    linarith only [ht,hx,ha,leading_upper (a+d)]
  · exact hr
  obtain ⟨d,hd,hh⟩ := exists_between (show (0:ℝ) < min (r/6) 0.0000001 from
    lt_min (by linarith only [hr]) (by norm_num))
  obtain ⟨hs,hc⟩ := lt_min_iff.mp hh
  have hb : Band (a-d) := ⟨by linarith only [hl,hc],by linarith only [hu,hd]⟩
  have ht := h.upper hb (by linarith only [hd])
  have hx := mul_neg_of_pos_of_neg hd (show -r+6*d < 0 by linarith only [hs])
  linarith only [ht,hx,ha,leading_upper (a-d)]

/-- One of the two certified exterior tests always lies within 0.0001
of any scalar minimizer. -/
theorem nearby (ha : separation a = leading) :
    ∃ b, Band b ∧ b ≠ a ∧ (b-a)^2 ≤ 0.0001^2 ∧
      0.578262473920 ≤ separation b := by
  obtain ⟨hl,hu⟩ := SectionTest.near_sample ha
  rcases le_total a 0.20318054 with ht|ht
  · refine ⟨0.20308054,by norm_num [Band],hl.ne,?_,SectionTest.exclude_left le_rfl⟩
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.0001)]
    exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hl]⟩
  refine ⟨0.20328054,by norm_num [Band],hu.ne',?_,SectionTest.exclude_right le_rfl⟩
  apply sq_le_sq.mpr
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.0001)]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [ht]⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
