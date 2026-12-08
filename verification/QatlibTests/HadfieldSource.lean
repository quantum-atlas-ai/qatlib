module

import Mathlib.Tactic.NormNum
public import Qatlib.Papers.HadfieldShad20.MainResults.DiagonalCost
public import Qatlib.Papers.HadfieldShad20.MainResults.DiagonalUpdate
public import Qatlib.Papers.HadfieldShad20.MainResults.SupportBoundary

/-! # Ordinary consumers for the locally biased shadow source review -/

set_option autoImplicit false
namespace QatlibTests.HadfieldSource
open Qatlib.Papers.HadfieldShad20.MainResults

/-- A missing active axis changes the mean, even for a single pure qubit. -/
public theorem missing_axis :
    SupportBoundary.shotMean ≠ GroupedExamples.tr (GroupedExamples.mul GroupedExamples.rho
      (GroupedExamples.pauli true)) := by
  obtain ⟨_,_,_,_,h0,h1⟩ := SupportBoundary.missing_axis_mean
  rw [h0,h1]
  decide +kernel

/-- A diagonal minimizer and a competitor have strictly different actual variances. -/
public theorem strict_variance :
    DiagonalCost.recordMean (7/12) (fun y => y^2) -
        (DiagonalCost.recordMean (7/12) id)^2 <
    DiagonalCost.recordMean (1/2) (fun y => y^2) -
        (DiagonalCost.recordMean (1/2) id)^2 := by
  obtain ⟨_, ha,hb,hc,hd,_⟩ := DiagonalCost.distinct_minimizers
  rw [ha,hb,hc,hd]
  norm_num

/-- Two successive synchronous updates reproduce the starting interior basis. -/
public theorem cycles_twice :
    DiagonalUpdate.step (DiagonalUpdate.step DiagonalUpdate.a) = DiagonalUpdate.a := by
  rw [DiagonalUpdate.two_cycle.1, DiagonalUpdate.two_cycle.2.1]

end QatlibTests.HadfieldSource
