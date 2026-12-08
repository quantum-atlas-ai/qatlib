module

import Qatlib.Papers.Influence26.InfluenceBound.Main

/-!
# Consumer signatures for the influence theorem on the two cubes
-/

open Qatlib.Papers.Influence26.InfluenceBound

example : PrintedConjecture := aaronson_ambainis
example : ExplicitBound := aaronson_ambainis_explicit
example : ExplicitBoundPM := aaronson_ambainis_pm
example : FbsDegreeBound → ExplicitBoundImproved := aaronson_ambainis_of_fbsDegreeBound

#print axioms aaronson_ambainis
#print axioms aaronson_ambainis_explicit
#print axioms aaronson_ambainis_pm
#print axioms aaronson_ambainis_of_fbsDegreeBound
