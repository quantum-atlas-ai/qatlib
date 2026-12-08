/-
Copyright (c) 2026 David Turturean. Released under the Apache License, Version 2.0.
Adapted for the Qatlib module system and Mathlib 4.35. See LICENSE and NOTICE in InfluenceBound.
Authors: David Turturean, Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Pack.Packing

/-!
# From the block inequality to the packing bound

* `Qatlib.Papers.Influence26.InfluenceBound.packingBound_of_block : BlockInequality → PackingBound`
  (Lemma 6.5 of the paper from Lemma 6.4; the proof is in `Qatlib/Papers/Influence26/InfluenceBound/Pack/Packing.lean`)
-/

@[expose] public section
