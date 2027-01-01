/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.RoughFailure.Median

@[expose] public section

/-!
# Failure of the proposed preliminary precision despite a good coarse estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.RoughFailure

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

open Qatlib.Papers.QCounting98.MainResults.Repetition

/-- The final precision suggested on p. 11 before choosing any integer convention. -/
def suggested (N : ℕ) (x : ℝ) : ℝ := 20 * sqrt (x * N)

/-- With N = 16 and one marked address, zero satisfies the printed rough error
bound. It is measured with positive mass on the stipulated first grid four, yet
produces the illegal precision zero even before considering any rounding convention. -/
theorem legal_input_bad_grid :
    (sourceMarked singletonInput).card = 1 ∧
    sqrt 16 = 4 ∧
    roughLaw.prob 0 = 735 / 1024 ∧ result 16 (0 : Fin 4) = 0 ∧
    |(1 : ℝ) - result 16 (0 : Fin 4)| < 2 * pi * sqrt 1 + pi ^ 2 ∧
    suggested 16 (result 16 (0 : Fin 4)) = 0 := by
  have h : result 16 (0 : Fin 4) = 0 := by simp [result, foldedEstimate, sourceFold]
  refine ⟨singleton_weight, by norm_num, zero_probability, h, ?_, ?_⟩
  · rw [h, Real.sqrt_one, sub_zero, abs_one]
    nlinarith [Real.pi_gt_three]
  simp [h, suggested]

/-- Even taking the median of any odd number of the stated pilot calls leaves a legal
precision with probability strictly below three quarters. This concerns the proposed
construction, independently of the valid positive-count existence result. -/
theorem admissible_probability (r : ℕ) :
    chance (batch roughLaw r) (fun ω => ∃ P : ℕ,
      4 ≤ P ∧ (P : ℝ) = suggested 16 (medianCount 16 r ω)) < 3 / 4 := by
  apply lt_of_le_of_lt _ ((median_nonzero r).trans (by norm_num))
  apply subevent
  intro ω h
  obtain ⟨P, hp, he⟩ := h
  intro hz
  simp [hz, suggested] at he
  omega

/-- Any deterministic integer grid selection that leaves zero at zero fails the same
admissibility bound. A positive safety offset changes this hypothesis. -/
theorem rounded_admissibility (r : ℕ) (d : ℝ → ℕ) (hd : d 0 = 0) :
    chance (batch roughLaw r) (fun ω =>
      4 ≤ d (suggested 16 (medianCount 16 r ω))) < 3 / 4 := by
  apply lt_of_le_of_lt _ ((median_nonzero r).trans (by norm_num))
  apply subevent
  intro ω h hz
  simp [hz, suggested, hd] at h

end Qatlib.Papers.QCounting98.MainResults.RoughFailure
