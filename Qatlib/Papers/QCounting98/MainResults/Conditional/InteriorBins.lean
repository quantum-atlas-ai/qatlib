/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.BoundaryBins
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The two folded bins at frequency one or above, including integral peaks
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}

/-- A nonzero integer frequency has a single exact bin after folding. All
other frequencies in this region use the two adjacent lower-half bins. -/
theorem away (hp : 4 ≤ P) (hl : 0 ≤ φ) (hu : φ ≤ 1/4)
    (he : (P : ℝ) * φ = f) (hf : 1 ≤ f) :
    threshold f < mass φ (near (P := P) f) := by
  obtain ⟨z, w, hs, hd, hz, hw⟩ := adjacent hp hl hu
  rw [he] at hz hw
  have hq : (w.val : ℝ) = z.val+1 := by exact_mod_cast hs
  have hz' : near f z := by
    rw [near, show sourceFold P z = z.val from min_eq_left (by omega)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hw' : near f w ∨ (z.val:ℝ) = f := by
    rw [near, show sourceFold P w = w.val from min_eq_left (by omega)]
    rcases hz.eq_or_lt with h | h
    · exact Or.inr h
    exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rcases hw' with h | h
  · have hk : 1 ≤ z.val := by
      have hz1 : 0 < (z.val : ℝ) := by linarith
      exact_mod_cast hz1
    have h₀ : 0 < f - z.val := by
      have := (abs_lt.mp (show |f - sourceFold P w| < 1 from h)).1
      rw [show sourceFold P w = w.val from min_eq_left (by omega)] at this
      linarith
    have h₁ : f-z.val < 1 := by linarith
    have hb := subset_mass φ (near f) {z, w} (by
      intro i hi
      rcases mem_insert.mp hi with h'|h'
      · rwa [h']
      rwa [mem_singleton.mp h'])
    rw [sum_pair (show z ≠ w by intro e; subst z; omega)] at hb
    apply lt_of_lt_of_le (interior hk (by linarith) h₀ h₁)
    exact le_trans (add_le_add (offset φ z (by rw [he]) h₀.ne')
      (offset φ w (by linarith) (by linarith))) hb
  have hh := one_mass φ (near f) z hz'
  rw [at_grid φ z (he.trans h.symm)] at hh
  exact lt_of_le_of_lt (remote (by linarith)) (lt_of_lt_of_le (by norm_num) hh)

end Qatlib.Papers.QCounting98.MainResults.Conditional
