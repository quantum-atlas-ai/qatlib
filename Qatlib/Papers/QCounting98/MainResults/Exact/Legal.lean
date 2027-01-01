/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Corollary
public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy

@[expose] public section

/-!
# Legal grids on every history and equivalence with the positive-sign Count samples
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

open Qatlib.Papers.QCounting98.MainResults.Count

/-- The first two calls use a legal integer grid on every nonempty domain. -/
theorem rough_legal (hN : 0 < N) : 4 ≤ nextCor4RoughGrid N := by
  have hp : 1 ≤ sqrt N := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  have hl : 80 * pi * sqrt N ≤ nextCor4RoughGrid N := Nat.le_ceil _
  exact_mod_cast (by nlinarith [Real.pi_gt_three] : (4 : ℝ) ≤ nextCor4RoughGrid N)

/-- Both factors in the protected final grid are at least one, even when the smaller
pilot value is zero or when the observations lie far outside their guarantee. -/
theorem last_legal (z : Pair N) : 48 ≤ observedFinalGrid z := by
  have hl : 0 ≤ pairMin z := by unfold pairMin firstReadout aeEstimate; positivity
  have hu := pairMin_le z
  have hs : (1 : ℝ) ≤ sqrt ((pairMin z + 1) * ((N : ℝ) - pairMin z + 1)) := by
    have h := mul_le_mul (show (1 : ℝ) ≤ pairMin z + 1 by linarith)
      (show (1 : ℝ) ≤ (N : ℝ) - pairMin z + 1 by linarith) zero_le_one (by linarith)
    simpa using Real.sqrt_le_sqrt h
  have hh : 48 * sqrt ((pairMin z + 1) * ((N : ℝ) - pairMin z + 1)) ≤
      observedFinalGrid z := Nat.le_ceil _
  exact_mod_cast (by linarith : (48 : ℝ) ≤ observedFinalGrid z)

/-- The physical clock laws of both the preliminary and last measurements agree with
the positive-sign Count implementation on the same grids. -/
theorem physical_labels (U : Preparation N) (F : Fin N → Bool)
    (V : Preparation (nextCor4RoughGrid N)) (z : Pair N)
    (L : Preparation (observedFinalGrid z)) :
    (sample V U F).prob z.1 * (sample V U F).prob z.2 = pairWeight U.pos F z ∧
      ∀ y, (sample L U F).prob y = actualFinalProb U.pos F z y := by
  constructor
  · rw [sample_law, sample_law, pairWeight, actualRoughProb_eq, actualRoughProb_eq]
    rfl
  intro y
  rw [sample_law, actualFinalProb_eq]
  rfl

/-- Independently verify the source rounding step at each reliable pair. -/
theorem reliable_last (U : Preparation N) (F : Fin N → Bool)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) {z : Pair N}
    (hz : z ∈ reliable N (sourceMarked F).card) (L : Preparation (observedFinalGrid z)) :
    8 / pi ^ 2 ≤ chance (sample L U F)
      (fun y => roundedCount N (observedFinalGrid z) y = (sourceMarked F).card) := by
  apply final_grid L U F (by omega) ((by decide : 4 ≤ 48).trans (last_legal z)) hp
  refine exceeds_threshold U.pos F (by exact_mod_cast hp) ?_ hz
  linarith [show 2 * ((sourceMarked F).card : ℝ) ≤ N by exact_mod_cast ht]

end Qatlib.Papers.QCounting98.MainResults.Exact
