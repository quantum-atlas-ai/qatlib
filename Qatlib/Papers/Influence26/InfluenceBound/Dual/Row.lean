/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Dual.RowAux
public import Qatlib.Papers.Influence26.InfluenceBound.Dual.Cover

/-!
# The row bound from the packing bound

`rowBoundPM_of_packing : PackingBound → RowBoundPM` (Theorem 6.8 of the paper from Lemma 6.5), by
`Dual.rowBoundPM_of_packing_of_cover` and `coverDuality`.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

/-- Fractional packing bounds yield pointwise rows for the bounded sign-cube function by covering duality. -/
theorem rowBoundPM_of_packing : PackingBound → RowBoundPM :=
  fun hPB => Dual.rowBoundPM_of_packing_of_cover hPB coverDuality

end Qatlib.Papers.Influence26.InfluenceBound
