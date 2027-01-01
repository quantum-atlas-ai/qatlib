/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Sine
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Windows
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.FoldedEstimate

@[expose] public section

/-!
# Relative-error success for the unmodified final call to Count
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

open Qatlib.Papers.QCounting98.MainResults.ActualCounting

/-- Lower-half labels are unchanged by folding. A narrow label on a grid at frequency
at least `1.47 c` therefore gives the strict `1/c` relative error. -/
theorem good_bin {c : ℕ} (hc : 1 ≤ c) {φ : ℝ} (hφ : φ ≤ 1 / 4)
    (hx : 147 / 100 * c ≤ (P : ℝ) * φ) (z : Fin P) (hz : 2 * z.val ≤ P)
    (hd : |(P : ℝ) * φ - z.val| ≤ 717 / 1000) :
    |foldedEstimate P z - Real.sin (pi * φ) ^ 2| < Real.sin (pi * φ) ^ 2 / c := by
  have hP : 0 < P := (Nat.zero_le z.val).trans_lt z.isLt
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  have h₁ : pi / P * ((P : ℝ) * φ) = pi * φ := by field_simp
  have h₂ : pi / P * z.val ≤ pi / 2 := by
    have h : 2 * (z.val : ℝ) ≤ P := by exact_mod_cast hz
    field_simp
    linarith
  have h₃ : pi / P * ((P : ℝ) * φ) ≤ pi / 2 := by
    rw [h₁]
    linarith [mul_le_mul_of_nonneg_left hφ Real.pi_pos.le, Real.pi_pos]
  have hf : sourceFold P z = z.val := min_eq_left (by omega)
  have h := relative_readout hc hx (k := z.val) (s := pi / P) (by positivity) hd h₃ h₂
  rw [h₁, div_mul_eq_mul_div] at h
  rw [foldedEstimate, hf]
  exact h

/-- The exact grid `cP` succeeds with probability at least `0.753` at every nonpremature
stop. The constant exceeds three quarters to leave room for earlier pilot errors. -/
theorem last_peak {c : ℕ} (hc : 1 ≤ c) (hP : 4 ≤ P) {φ : ℝ}
    (hl : 0 ≤ φ) (hu : φ ≤ 1 / 4) (hx : 147 / 100 ≤ (P : ℝ) * φ) :
    753 / 1000 ≤ mass φ (fun z : Fin (c * P) =>
      |foldedEstimate (c * P) z - Real.sin (pi * φ) ^ 2| < Real.sin (pi * φ) ^ 2 / c) := by
  have hk : 4 ≤ c * P := hP.trans (Nat.le_mul_of_pos_left P hc)
  have hr : 147 / 100 * c ≤ ((c * P : ℕ) : ℝ) * φ := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg c)]
  exact narrow hk hl hu _ (good_bin hc hu hr)

end Qatlib.Papers.QCounting98.MainResults.Frequency
