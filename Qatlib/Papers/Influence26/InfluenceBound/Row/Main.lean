/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Row.Markov
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Block

/-!
# The block inequality

`blockInequality : BlockInequality` is the block inequality (Lemma 6.4 of the paper). It follows
from `blockInequality_of_markov` (`Qatlib/Papers/Influence26/InfluenceBound/Row/Block.lean`) and `markovEndpoint` (`Qatlib/Papers/Influence26/InfluenceBound/Row/Markov.lean`).
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound

/-- The block inequality (`BlockInequality` of `Qatlib/Papers/Influence26/InfluenceBound/RowDefs.lean`). -/
theorem blockInequality : BlockInequality := blockInequality_of_markov markovEndpoint

end Qatlib.Papers.Influence26.InfluenceBound
