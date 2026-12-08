/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Dual.Cover
public import Qatlib.Papers.Influence26.InfluenceBound.Dual.Row

/-!
# Duality and the row bound

* `coverDuality : CoverDuality`
  (linear-programming duality between fractional packings and rows; it corresponds to
  Proposition 6.7 of the paper, which is `Dual.exists_cover`; file `Qatlib/Papers/Influence26/InfluenceBound/Dual/Cover.lean`, helpers in
  `Sets`, `Functional`, `Core`)
* `rowBoundPM_of_packing : PackingBound → RowBoundPM`
  (the row bound, Theorem 6.8 of the paper, from the packing bound, Lemma 6.5; file `Qatlib/Papers/Influence26/InfluenceBound/Dual/Row.lean`,
  helper in `RowAux`)
-/

@[expose] public section
