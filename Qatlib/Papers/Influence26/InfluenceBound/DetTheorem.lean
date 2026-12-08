/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.DetLow.Main
public import Qatlib.Papers.Influence26.InfluenceBound.DetBij.Main

/-!
# The determinant inequality, assembled

The determinant inequality (Corollary 3.2 of the paper), from the two halves of its proof:

* `Qatlib.Papers.Influence26.InfluenceBound.DetLow.lowestUnit`, `Qatlib.Papers.Influence26.InfluenceBound.DetLow.lowestBound`
  (directory `DetLow`),
* `Qatlib.Papers.Influence26.InfluenceBound.DetBij.detInequality_of_lowest` (directory `DetBij`).
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

/-- The determinant inequality (Corollary 3.2 of the paper), with no hypothesis. -/
theorem detInequality : DetInequality :=
  DetBij.detInequality_of_lowest DetLow.lowestUnit DetLow.lowestBound

end Qatlib.Papers.Influence26.InfluenceBound
