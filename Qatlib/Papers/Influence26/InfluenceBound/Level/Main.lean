/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Level.Integrated
public import Qatlib.Papers.Influence26.InfluenceBound.Level.Increments

/-!
# Real functions with a row at every point: the three implications

Section 7 of the paper.

* `Qatlib.Papers.Influence26.InfluenceBound.integratedAllPairs_of_allPairs :
  AllPairsInequality → IntegratedAllPairsInequality`
  (the integrated all-pairs inequality, Proposition 7.4 of the paper, from the all-pairs
  inequality for Boolean functions, Proposition 5.2, applied to the level functions `1_{f > t}`
  and integrated over the level `t`; file `Qatlib/Papers/Influence26/InfluenceBound/Level/Integrated.lean`, helpers in `Rows`, `AllPairs`,
  `Integral`)
* `Qatlib.Papers.Influence26.InfluenceBound.thirdMoment_of_integratedAllPairs :
  IntegratedAllPairsInequality → ThirdMomentInequality`
  (the third-moment inequality, Theorem 7.6, from the integrated all-pairs inequality and the
  lemma that removes the weights, Lemma 5.3, which is in `Qatlib/Papers/Influence26/InfluenceBound/TwoSided/CauchySchwarz.lean`; file
  `Qatlib/Papers/Influence26/InfluenceBound/Level/ThirdMoment.lean`)
* `Qatlib.Papers.Influence26.InfluenceBound.meanIncrement_of_thirdMoment : ThirdMomentInequality → MeanIncrementBound`
  (the bound for the mean absolute increments, Theorem 7.10, from the third-moment inequality at
  a median; file `Qatlib/Papers/Influence26/InfluenceBound/Level/Increments.lean`, helpers in `Basic`, `Median`)
-/

@[expose] public section
