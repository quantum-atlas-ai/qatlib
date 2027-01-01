/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Tree

@[expose] public section

/-!
# Deterministic empty-input output and the exact paid precision on that branch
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

private theorem concentrated {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (x : X) (h : p.prob x = 1) (f : X → ℝ) : p.expect f = f x := by
  unfold FinDist.expect
  rw [sum_eq_single x]
  · rw [h, one_mul]
  · intro y _ hy
    have hl := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({y, x} : Finset X)) (fun z _ _ => p.nonneg z)
    rw [sum_pair hy, h, p.sum_one] at hl
    have hz : p.prob y = 0 := by linarith [p.nonneg y]
    rw [hz, zero_mul]
  · simp

/-- The first grid outcome on an empty database is the zero clock label. -/
def zeroLabel (hN : 0 < N) : Fin (nextCor4RoughGrid N) :=
  ⟨0, by have := nextCor4_rough_grid_two hN; omega⟩

/-- The data-dependent last precision is nonzero even when both rough values are zero. -/
theorem empty_grid (hN : 0 < N) :
    observedFinalGrid (N := N) (zeroLabel hN, zeroLabel hN) =
      ⌈48 * sqrt ((N : ℝ) + 1)⌉₊ := by
  simp [observedFinalGrid, nextCor4Grid, firstReadout, aeEstimate, zeroLabel]

/-- The full tree on empty input returns zero with certainty, paying for the two rough
calls and the protected final call. -/
theorem empty_eval (hN : 0 < N) (F : Fin N → Bool) (hz : (sourceMarked F).card = 0)
    (p : ℝ) (g : ℤ → ℝ) :
    Adaptive.eval hN (sourceMarked F) p g (tree hN) =
      p * ((2 * nextCor4RoughGrid N + ⌈48 * sqrt ((N : ℝ) + 1)⌉₊ : ℕ) : ℝ) + g 0 := by
  let z := zeroLabel hN
  let S := sourceMarked F
  have h : (counting hN S (nextCor4_rough_grid_two hN)).prob z = 1 :=
    (nextCor4_zero_branch hN S _ (nextCor4_rough_grid_two hN) hz z rfl).1
  have hh : (pairLaw hN S (nextCor4_rough_grid_two hN)).prob (z, z) = 1 := by
    change (counting hN S (nextCor4_rough_grid_two hN)).prob z *
      (counting hN S (nextCor4_rough_grid_two hN)).prob z = 1
    rw [h, one_mul]
  let m := observedFinalGrid (N := N) (z, z)
  have hm : 2 ≤ m := observedFinalGrid_two hN _
  let y : Fin m := ⟨0, by omega⟩
  obtain ⟨hy, hy'⟩ := nextCor4_zero_branch hN S m hm hz y rfl
  rw [tree, pair_eval]
  simp only [Access.select, Bool.false_eq_true, ite_false]
  rw [concentrated _ (z, z) hh, readout]
  have he : (counting hN (sourceMarked F) hm).prob y = 1 := hy
  rw [concentrated _ y he]
  have hr : nearest N m y = 0 := hy'
  change p * ((2 * nextCor4RoughGrid N : ℕ) : ℝ) + (p * m + g (nearest N m y)) = _
  rw [hr, show m = _ from empty_grid hN, Nat.cast_add, mul_add, add_assoc]

end Qatlib.Papers.QCounting98.MainResults.Exact
