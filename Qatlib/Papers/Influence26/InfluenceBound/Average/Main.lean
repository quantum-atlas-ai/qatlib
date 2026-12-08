/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Average.Influence

/-!
# Averaging over coordinates: from the mean absolute increments to the influences

Section 8 of the paper.

* `Qatlib.Papers.Influence26.InfluenceBound.influence_of_meanIncrement : MeanIncrementBound → InfluenceUpperBound`
  (the bound for the influences of a function with rows of cost at most `K`, Theorem 8.3 of the
  paper, from the bound for the mean absolute increments, Theorem 7.10, applied to the average
  of the function over a set of coordinates; file `Qatlib/Papers/Influence26/InfluenceBound/Average/Influence.lean`, helpers in `Coordinate`,
  `Iterate`)
-/

@[expose] public section
