/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Empty

@[expose] public section

/-!
# A uniform square-root cost and success statement including the empty input
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Exact

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem empty_price (hN : 0 < N) :
    let cost := ((2 * nextCor4RoughGrid N + ⌈48 * sqrt ((N : ℝ) + 1)⌉₊ : ℕ) : ℝ)
    sqrt N ≤ cost ∧ cost ≤ (160*pi+291)*sqrt N := by
  intro cost
  have h₀ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ sqrt N := by simpa using Real.sqrt_le_sqrt h₀
  have h₂ : sqrt ((N : ℝ)+1) ≤ 2 * sqrt N := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity, by linarith⟩
  have hl : 80 * pi * sqrt N ≤ nextCor4RoughGrid N := Nat.le_ceil _
  have hu := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 48 * sqrt ((N : ℝ)+1))
  have hs : 0 ≤ (⌈48 * sqrt ((N : ℝ)+1)⌉₊ : ℝ) := Nat.cast_nonneg _
  unfold cost
  push_cast
  exact ⟨by nlinarith [Real.pi_gt_three], by linarith [roughGrid_le N]⟩

/-- The exact counter's cost scale is corrected at zero to `√((t+1)N)`. -/
def queryScale (N t : ℕ) : ℝ := sqrt (((t : ℝ)+1) * N)

/-- One measured algorithm covers every promised weight, including zero. Its bounds
remain finite and positive at the empty set. -/
theorem tree_uniform (hN : 0 < N) (F : Fin N → Bool) (ht : 2 * (sourceMarked F).card ≤ N) :
    3/4 ≤ probability hN (sourceMarked F) (fun v => v = ((sourceMarked F).card : ℤ)) (tree hN) ∧
    queryScale N (sourceMarked F).card ≤ meanQueries hN (sourceMarked F) (tree hN) ∧
    meanQueries hN (sourceMarked F) (tree hN) ≤
      (160*pi + 291)*queryScale N (sourceMarked F).card := by
  rcases Nat.eq_zero_or_pos (sourceMarked F).card with hz | hp
  · unfold probability meanQueries
    rw [empty_eval hN F hz, empty_eval hN F hz, hz]
    simpa [queryScale] using And.intro (by norm_num : (3 : ℝ) / 4 ≤ 1) (empty_price hN)
  have ht' : 1 ≤ ((sourceMarked F).card : ℝ) := by exact_mod_cast hp
  have hl : queryScale N (sourceMarked F).card ≤
      15 * sqrt ((sourceMarked F).card * (N : ℝ)) := by
    rw [queryScale, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg N),
        Nat.cast_nonneg (α := ℝ) N]⟩
  have hu : sqrt ((sourceMarked F).card * (N : ℝ)) ≤ queryScale N (sourceMarked F).card :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  rw [tree_success, tree_cost]
  obtain ⟨hs, ha, hb⟩ := positive_counter hN F hp ht
  exact ⟨hs, hl.trans ha, hb.trans (mul_le_mul_of_nonneg_left hu (by positivity))⟩

end Qatlib.Papers.QCounting98.MainResults.Exact
