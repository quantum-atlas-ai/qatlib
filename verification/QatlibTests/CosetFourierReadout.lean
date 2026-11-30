/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonabelianHSP98.MainResults.CosetFourierReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NonabelianHSP98.MainResults
open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup
open Qatlib.Foundations.PureStateMath

/-! A strict consumer uses the trivial subgroup of the order-two wreath product. -/

example (g : Wreath 0) :
    Normalized (normalizedWreathDft (wreathCosetState (⊥ : Subgroup (Wreath 0)) g)) :=
  normalized_wreath_coset_fourier ⊥ g

#check wreath_sampling_one_query
