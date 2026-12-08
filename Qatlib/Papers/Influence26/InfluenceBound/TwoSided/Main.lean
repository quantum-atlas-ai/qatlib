/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.TwoSided.Antipodal
public import Qatlib.Papers.Influence26.InfluenceBound.TwoSided.AllPairs
public import Qatlib.Papers.Influence26.InfluenceBound.TwoSided.RemoveWeights

/-!
# From the determinant inequality to the two-sided inequality: the three implications

* `Qatlib.Papers.Influence26.InfluenceBound.antipodal_of_det : DetInequality → AntipodalInequality`
  (the antipodal inequality, Theorem 4.3 of the paper, from the determinant inequality,
  Corollary 3.2);
* `Qatlib.Papers.Influence26.InfluenceBound.allPairs_of_antipodal : AntipodalInequality → AllPairsInequality`
  (the all-pairs inequality, Proposition 5.2, from the antipodal inequality);
* `Qatlib.Papers.Influence26.InfluenceBound.twoSided_of_allPairs : AllPairsInequality → TwoSidedInequality`
  (the two-sided inequality, Theorem 5.4, from the all-pairs inequality and the lemma that
  removes the weights, Lemma 5.3).
-/

@[expose] public section
