/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.ProfileFftBound.CanonicalComplementFFTConsumers

@[expose] public section

/-!
# Arithmetic work in the complementary-polynomial FFT algorithms

The two FFT algorithms of arXiv:2406.04246v2 use arithmetic work
proportional to the number of Fourier samples times the transform depth.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.LaurentPolys.ProfileFftBound

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The four counted operations of Algorithm 1 cost at most a uniform constant
times the grid length times the FFT depth, with the length-one grid allowed. -/
theorem source_algorithm_one_fft_work (P : Polynomial ℂ) (d m : ℕ) :
    let run := canonicalComplementFourierRun P d m
    run.multiplications + run.additions + run.logarithms + run.exponentials ≤
      16 * ((m + 1) * 2 ^ m) := by
  dsimp only
  obtain ⟨hMul, hAdd, hLog, hExp⟩ := canonicalComplementFourierRun_cost P d m
  rw [hMul, hAdd, hLog, hExp, show 4 * m * 2 ^ m = 4 * (m * 2 ^ m) by ac_rfl,
    Nat.add_mul, one_mul, Nat.mul_add]
  have hGrid : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  omega

/-- The corresponding work bound for Algorithm 2 includes scaling the input
coefficients on a grid with at least as many points as retained coefficients. -/
theorem source_algorithm_two_fft_work (P : Polynomial ℂ) (d m : ℕ) (ε : ℝ)
    (hGrid : d + 1 ≤ 2 ^ m) :
    let run := canonicalComplementAlgorithmTwoRun P d m ε
    run.multiplications + run.additions + run.logarithms + run.exponentials ≤
      16 * ((m + 1) * 2 ^ m) := by
  dsimp only
  obtain ⟨hMul, hAdd, hLog, hExp⟩ := canonicalComplementAlgorithmTwoRun_cost P d m ε
  rw [hMul, hAdd, hLog, hExp, show 5 * m * 2 ^ m = 5 * (m * 2 ^ m) by ac_rfl,
    Nat.add_mul, one_mul, Nat.mul_add]
  omega

end Qatlib.Papers.CompQSPBernt25.MainResults
