module

public import Qatlib.Papers.HuLocalShad22.PosteriorMoments

/-!
# Ordinary consumption of the finite Born posterior moment law

An ordinary import recovers the first two moments of the finite conditional
Born posterior.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.HuLocalShad22

open Qatlib.Papers.HuLocalShad22.PosteriorMoments

/-- A library consumer obtains the Born law and moments directly from the source proposition. -/
theorem measured_posterior_moments : PosteriorMomentLaw :=
  born_posterior_moment_law

end QatlibTests.Papers.HuLocalShad22
