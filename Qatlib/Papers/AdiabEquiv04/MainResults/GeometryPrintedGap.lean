/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPhysicalNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryGapTransport

@[expose] public section

/-!
# The full geometrical gap at the paper's penalty

The weight in [AharonovEtAl2007Adiabatic], §4.4, is
`J = ε⁻² L⁶`. For `0 < ε ≤ 1` and at least
ten arranged slots it retains half the inverse-square legal
gap. This gives the uniform asymptotic gap in Lemma 4.7.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The weight printed at the start of the source two-dimensional construction. -/
def geometryPrintedPenalty (L : ℕ) (ε : ℝ) : ℝ :=
  (ε ^ 2)⁻¹ * (L : ℝ) ^ 6

/-- The printed penalty dominates the physical coupling threshold for sufficiently many slots. -/
theorem geometry_printed_penalty_large {n R : ℕ} (hL : 10 ≤ clockLength n R)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    let L := (clockLength n R : ℝ)
    let K := (n : ℝ) + 2 * L
    2 * K + 12 * L ^ 2 * K ^ 2 ≤ geometryPrintedPenalty (clockLength n R) ε := by
  intro L K
  have hL₁₀ : 10 ≤ L := by
    change (10 : ℝ) ≤ (clockLength n R : ℝ)
    exact_mod_cast hL
  have hL₀ : 0 ≤ L := by linarith
  have hR : 1 ≤ R := by
    by_contra! h
    have hzero : R = 0 := by omega
    simp [clockLength, hzero] at hL
  have hnL : 2 * (n : ℝ) ≤ L := by
    change 2 * (n : ℝ) ≤ (clockLength n R : ℝ)
    exact_mod_cast (show 2 * n ≤ clockLength n R by
      simpa [clockLength] using Nat.mul_le_mul_left (2 * n) hR)
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hKle : K ≤ 5 / 2 * L := by dsimp only [K]; linarith
  have hK2 : K ^ 2 ≤ (5 / 2 * L) ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul hKle hKle hK₀ (show 0 ≤ 5 / 2 * L by positivity)
  have hquad : 12 * L ^ 2 * K ^ 2 ≤ 75 * L ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hK2 (by positivity : 0 ≤ 12 * L ^ 2)]
  have hLpow : L ≤ L ^ 4 := by
    calc
      L = L * 1 := (mul_one _).symm
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ L)) hL₀
      _ = _ := by ring
  have hlin : 2 * K ≤ 5 * L ^ 4 := by linarith only [hKle, hLpow]
  have hL2 : 100 ≤ L ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL₁₀) (show 0 ≤ L + 10 by positivity)]
  have hbig : 100 * L ^ 4 ≤ L ^ 6 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL2 (pow_nonneg hL₀ 4)]
  have hε₂ : ε ^ 2 ≤ 1 := by
    nlinarith only [hε', mul_nonneg hε.le (sub_nonneg.mpr hε')]
  have hinv : 1 ≤ (ε ^ 2)⁻¹ := by
    simpa only [one_div, inv_one] using
      one_div_le_one_div_of_le (by positivity : 0 < ε ^ 2) hε₂
  have hpen : L ^ 6 ≤ geometryPrintedPenalty (clockLength n R) ε := by
    simpa only [geometryPrintedPenalty, L, one_mul] using
      mul_le_mul_of_nonneg_right hinv (pow_nonneg hL₀ 6)
  exact (show 2 * K + 12 * L ^ 2 * K ^ 2 ≤ L ^ 6 by
    nlinarith only [hlin, hquad, hbig, pow_nonneg hL₀ 4]).trans hpen

/-- An explicit sufficient weight retains half the legal gap in the corrected full geometry. -/
theorem geometry_full_gap_large_penalty {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hJ : let L := (clockLength n R : ℝ)
      let K := (n : ℝ) + 2 * L
      2 * K + 12 * L ^ 2 * K ^ 2 ≤ J) :
    GapAtLeast (geometryPath h C J s) (1 / (12 * (clockLength n R : ℝ) ^ 2)) := by
  let L := (clockLength n R : ℝ)
  let K := (n : ℝ) + 2 * L
  have hLpos : 0 < L := by
    change (0 : ℝ) < (clockLength n R : ℝ)
    exact_mod_cast (show 0 < clockLength n R by omega)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  change 2 * K + 12 * L ^ 2 * K ^ 2 ≤ J at hJ
  have hJstrict : 2 * K < J := by linarith only [hJ, show 0 < 12 * L ^ 2 * K ^ 2 by positivity]
  have he := geometry_full_gap_of_cross_bound h hL C J K s hs hs' hJstrict hKpos.le
    (geometry_cross_bound h hL C s hs hs')
  have herror : K ^ 2 / (J - 2 * K) ≤ 1 / (12 * L ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [hJ]
  have hhalf : 1 / (12 * L ^ 2) + 1 / (12 * L ^ 2) = 1 / (6 * L ^ 2) := by
    field_simp [ne_of_gt hLpos]
    ring
  obtain ⟨hh, hg⟩ := he
  refine ⟨hh, ?_⟩
  change 1 / (6 * L ^ 2) - K ^ 2 / (J - 2 * K) ≤ _ at hg
  linarith only [herror, hhalf, hg]

/-- Lemma 4.7's full-space spectral gap at the printed weight on the corrected lattice. -/
theorem geometry_printed_gap {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (ε s : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    GapAtLeast (geometryPath h C (geometryPrintedPenalty (clockLength n R) ε) s)
      (1 / (12 * (clockLength n R : ℝ) ^ 2)) :=
  geometry_full_gap_large_penalty h (by omega) C _ s hs hs'
    (geometry_printed_penalty_large hL ε hε hε')

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
