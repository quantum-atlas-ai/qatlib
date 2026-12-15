/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.OperatorNorm

@[expose] public section

/-!
# The ordered-search cutoff matrix

[HoyerNeerbekShi2001], Lemma 6, defines `B_N` using one-based indices and zeros past
the last retained anti-diagonal. The complex matrix on `Fin N` below uses the source
labels `k = i + 1` and `ℓ = j + 1` in both the cutoff and the denominator.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.SpectralForms.HilbertBounds

namespace Qatlib.Papers.SortDistinct01.MainResults.Hilbert

/-- The matrix `B_N` from the source, with its one-based reciprocal entries. -/
def orderedSearchMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  let k := i.val + 1
  let l := j.val + 1
  if k + l ≤ n + 1 then (((k + l - 1 : ℕ) : ℂ))⁻¹ else 0

/-- Reindexing the source labels by zero gives the finite anti-diagonal Hilbert truncation. -/
theorem ordered_search_matrix_eq (n : ℕ) : orderedSearchMatrix n = truncatedHilbert n := by
  ext i j
  by_cases h : i.val + j.val < n
  · have hcut : i.val + 1 + (j.val + 1) ≤ n + 1 := by omega
    have hden : i.val + 1 + (j.val + 1) - 1 = i.val + j.val + 1 := by omega
    simp [orderedSearchMatrix, truncatedHilbert, h, hcut, hden, hilbEntry, one_div]
  · have hcut : ¬ i.val + 1 + (j.val + 1) ≤ n + 1 := by omega
    simp [orderedSearchMatrix, truncatedHilbert, h, hcut]

/-- The complex Euclidean operator norm of the finite source matrix `B_N` is at most π. -/
theorem ordered_search_matrix_norm_le (n : ℕ) : ‖orderedSearchMatrix n‖ ≤ Real.pi := by
  rw [ordered_search_matrix_eq]
  exact truncated_norm_le_pi n

end Qatlib.Papers.SortDistinct01.MainResults.Hilbert
