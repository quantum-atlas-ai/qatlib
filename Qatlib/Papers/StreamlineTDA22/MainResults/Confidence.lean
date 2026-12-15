/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.PreparedRelativeAeCertifiedStopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Independent confidence repetitions for persistent Betti estimation

[StreamlineTDA22], Theorem 1 and Appendix D, Eqs. (71) and (79)
use logarithmically many incoherent repetitions. The finite distribution
proof below gives the median's confidence once the individual circuit
has the stated constant probability of reaching its error band.
-/

set_option autoImplicit false

noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- The number of pairs of independent repetitions for the median estimate. -/
def repeatPairs (η : ℝ) : ℕ :=
  ⌈Real.log η / Real.log (8 / 9)⌉₊

/-- At the explicit logarithmic repetition count, the geometric part of
the failure bound is at most the requested positive failure level. -/
theorem repeatPairs_bound (η : ℝ) (hη : 0 < η) :
    (8 / 9 : ℝ) ^ (repeatPairs η) ≤ η := by
  have hbase : (0 : ℝ) < 8 / 9 := by norm_num
  have hlog : Real.log (8 / 9 : ℝ) < 0 := Real.log_neg hbase (by norm_num)
  have hceil : Real.log η / Real.log (8 / 9) ≤ (repeatPairs η : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonpos_right hceil hlog.le
  rw [div_mul_cancel₀ _ hlog.ne] at hmul
  calc
    (8 / 9 : ℝ) ^ (repeatPairs η) =
        Real.exp (Real.log (8 / 9) * (repeatPairs η : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase]
    _ ≤ Real.exp (Real.log η) := by
      apply Real.exp_le_exp.mpr
      rwa [mul_comm]
    _ = η := Real.exp_log hη

/-- With per-repetition failure mass at most one third, the median of the
specified independent, incoherent repetitions fails with probability at most
`η` for the same error tolerance. -/
theorem median_confidence {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (estimate : X → ℝ) (target error η : ℝ)
    (herr : 0 ≤ error) (hη : 0 < η)
    (hsingle : Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean.mass (I := X) p
      (fun x : X => error < |estimate x - target|) ≤ 1 / 3) :
    p.probEvent (fun ω : Fin (2 * repeatPairs η + 1) → X =>
      error < |sortedBlockMedian (repeatPairs η) (fun k => estimate (ω k)) - target|) ≤ η := by
  apply (sorted_median_failure_precise p estimate _ target error herr hsingle).trans
  have hpow : 0 ≤ (8 / 9 : ℝ) ^ repeatPairs η := by positivity
  exact (mul_le_of_le_one_left hpow (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans
    (repeatPairs_bound η hη)

end Qatlib.Papers.StreamlineTDA22.MainResults
