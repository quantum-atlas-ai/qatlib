/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.TreeCoverings.FairPebbles

open Qatlib.Foundations.TreeCoverings.PebbledTree

example : (pairedLeafCover 3 4).numLeaves = 10 :=
  pairedLeafCover_numLeaves 3 4

example : (pairedLeafCover 3 4).colorTotal 2 = 5 :=
  pairedLeafCover_colorTotal 2 4

example : TightFrom 0 balancedEightCover := balancedEightCover_tight

example : balancedEightCover.colorTotal 1 = 3 := balancedEightCover_colorTotal 1
