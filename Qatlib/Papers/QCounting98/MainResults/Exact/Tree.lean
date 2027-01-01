/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Lower
public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Pair
public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Exact

@[expose] public section

/-!
# The three-call adaptive counting tree and nearest-integer terminal readout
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

/-- The integer decoder is nearest rounding with half-integer ties upward. -/
theorem decoded (N M : ℕ) (y : Fin M) : nearest N M y = (roundedCount N M y : ℤ) := by
  rw [roundedCount_int_value]
  rfl

/-- Two independent rough observations and the positive adaptive final grid.
The control flow and the nearest-integer decoder depend only on known sizes and labels. -/
def tree (hN : 0 < N) : Routine :=
  pair false (nextCor4_rough_grid_two hN) fun z =>
    decode (nearest N) (observedFinalGrid z) (observedFinalGrid_two hN z)

/-- The sampled pilot pair in the tree has precisely the previously measured law. -/
theorem rough_probability (hN : 0 < N) (F : Fin N → Bool) (z : Pair N) :
    (pairLaw hN (sourceMarked F) (nextCor4_rough_grid_two hN)).prob z = pairWeight hN F z := by
  rw [pairWeight, actualRoughProb_eq, actualRoughProb_eq]
  rfl

/-- The final sample conditioned on the observed grid realizes its measured distribution. -/
theorem last_probability (hN : 0 < N) (F : Fin N → Bool) (z : Pair N)
    (y : Fin (observedFinalGrid z)) :
    (counting hN (sourceMarked F) (observedFinalGrid_two hN z)).prob y =
      actualFinalProb hN F z y := by
  rw [actualFinalProb_eq]
  rfl

/-- This identity evaluates the measured tree with both a terminal reward and a price
per queried bit. Its right side includes all pilot and final labels. -/
theorem tree_eval (hN : 0 < N) (F : Fin N → Bool) (p : ℝ) (g : ℤ → ℝ) :
    Adaptive.eval hN (sourceMarked F) p g (tree hN) =
      ∑ z : Pair N, pairWeight hN F z *
        (p * ((2 * nextCor4RoughGrid N + observedFinalGrid z : ℕ) : ℝ) +
          ∑ y : Fin (observedFinalGrid z), actualFinalProb hN F z y *
            g (roundedCount N (observedFinalGrid z) y)) := by
  rw [tree, pair_eval]
  simp only [readout, Access.select, Bool.false_eq_true, ite_false]
  rw [price_pair]
  simp only [FinDist.expect, rough_probability, last_probability, decoded]

/-- The adaptive machine pays exactly the expected query count bounded above and below. -/
theorem tree_cost (hN : 0 < N) (F : Fin N → Bool) :
    meanQueries hN (sourceMarked F) (tree hN) = actualExactExpectedQueries hN F := by
  rw [meanQueries, tree_eval, average_bill]
  simp

/-- The numerical success probability is exactly that of the three-call analysis. -/
theorem tree_success (hN : 0 < N) (F : Fin N → Bool) :
    probability hN (sourceMarked F) (fun v => v = ((sourceMarked F).card : ℤ)) (tree hN) =
      actualExactSuccessMass hN F := by
  rw [probability, tree_eval, actualExactSuccessMass, Fintype.sum_prod_type]
  simp only [zero_mul, zero_add, Int.natCast_inj, mul_ite, mul_one, mul_zero, pairWeight,
    sum_filter]

end Qatlib.Papers.QCounting98.MainResults.Exact
